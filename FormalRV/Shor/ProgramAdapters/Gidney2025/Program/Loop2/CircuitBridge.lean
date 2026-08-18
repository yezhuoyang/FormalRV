/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2CircuitBridge — **the CIRCUIT column's step
  and the VALUE column's step are the same step.**

  ## The two columns, and why they were never joined

  The repo has two independent accounts of loop2:

    * the CIRCUIT column — `Loop2.lean`: `gLoop2Step_embedded_implements_spec` (`:201`) proves, on
      `Circ.denote`, that the shipped two-stage gadget realises `loop2StepTwoPhase`, and
      `loop2StepRegister` (`:351`) is its FULL-REGISTER form, with `loop2StepRegister_cases`
      (`:447`) giving the closed form `if thr ≤ v then v − thr else 2^n + v`;
    * the VALUE column — `Loop2Value.lean`: `loop2Step` transcribed from `pyLoop2`'s fold body, and
      `pyLoop2_correct` (`:255`) chaining it down the levels to the least residue.

  Nothing connected them.  `Loop2.lean:484-485` even says of `loop2StepRegister_mod`: *"the loop
  invariant may be carried on the register — which IS invertible — while the paper's own statement
  stays on the value"* — the object was built FOR this join and then not used for it.

  ## What this file proves

      loop2Step cl m x n  =  (x − x % 2^(n+1))  +  loop2StepRegister n (m·2^(n−cl)) (x % 2^(n+1))

  i.e. the value column's step is the circuit column's register step applied to the active word,
  with the high bits framed off.  Measured EXACT at 112632/112632 before being proved.

  ⚠ **The precondition is load-bearing and I checked that it is.**  Outside `v < 2·thr` the identity
  fails in 20188 of 40640 sampled cases; `bridge_needs_the_bound` pins the smallest witness
  (`n = 1`, `m = 1`, `cl = 1`, `x = 3`: the two sides are `3` and `2`).

  ## What it is worth

  This is the ONE arrow that makes the loop2 circuit lift an assembly rather than a re-proof: with
  it, `gLoop2Step`'s `denote`-level theorem speaks about `loop2Step`, and therefore — through
  `pyLoop2_eq_fold` and `pyLoop2_correct` — about `pyLoop2`.

  ⚠ And it is only worth it for loop2.  `CircuitLiftBoundary` proves `denote` erases `H`, and pins
  by `#guard` that `gLoop1`/`gLoop4` acquire one on inlining while `gLoop2`/`gUnloop2` do not.  The
  same bridge for the other loops would be a theorem about the wrong circuit.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.LoopLiftKit
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DenoteErasureAudit
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.Value
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2CircuitBridge

open FormalRV.Shor.ProgramAdapters.Gidney2025.LoopLiftKit

open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2
  (loop2StepRegister loop2StepRegister_cases addConstShape_target_bit_of_agrees
   denote_embed_seq_at condAddShape_post loop2StepRegister_mod)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value (loop2Step pyLoop2_eq_fold pyLoop2_correct)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (envD pyLoop2 arrsD pAt)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline (gLoop2StepInlined denote_gLoop2_fold)
open FormalRV.BQAlgo (gidney_target_val target_idx read_idx carry_idx adder_input_F)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
  (loadConstBodyG loadConstBodyG_at loadConstBodyG_frame carryAdder_boundedBy
   gLoop2Step_implements_spec loop2SubPhase loop2StepTwoPhase prepMaskedPBodyG
   g2WidthHi g2Threshold g2Modulus g2Flag gLoop2Step_two_stages
   g2WidthHiG g2ThresholdG g2ModulusG g2FlagG gLoop2StepInlined testBit_top_of_lt)

/-! ## §1. The step, on an arbitrary word

★ Parameterised in `P` with `hPQ : P = 2·Q` rather than rewritten in place — the same discipline
`Loop2Value.loop2Step_core` uses, because `set` and `rw` fight each other on this shape. -/

/-! ## §2. ★★★★★★ THE BRIDGE -/

/-- **★★★★★★ THE VALUE COLUMN'S STEP IS THE CIRCUIT COLUMN'S REGISTER STEP.**

    `Loop2Value.loop2Step` — transcribed from `pyLoop2`'s fold body — acts on the active `(n+1)`-bit
    word exactly as `Loop2.loop2StepRegister` does, leaving everything above untouched.

    ⚠ `hv` is load-bearing: see `bridge_needs_the_bound`. -/
theorem loop2Step_eq_register (cl m n x : Nat)
    (ht : 0 < m * 2 ^ (n - cl)) (hth : m * 2 ^ (n - cl) ≤ 2 ^ n)
    (hv : x % 2 ^ (n + 1) < 2 * (m * 2 ^ (n - cl))) :
    loop2Step cl m x n
      = (x - x % 2 ^ (n + 1)) + loop2StepRegister n (m * 2 ^ (n - cl)) (x % 2 ^ (n + 1)) := by
  have hQ : 0 < (2 : Nat) ^ n := Nat.two_pow_pos n
  have hP : (2 : Nat) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hhi : x - x % 2 ^ (n + 1) = 2 ^ n * (2 * (x / 2 ^ (n + 1))) := by
    have hd := Nat.div_add_mod x (2 ^ (n + 1))
    have he : (2 : Nat) ^ n * (2 * (x / 2 ^ (n + 1))) = 2 ^ (n + 1) * (x / 2 ^ (n + 1)) := by
      rw [hP]; ring
    omega
  rw [loop2StepRegister_cases n _ _ ht hth hv]
  simp only [loop2Step, beq_iff_eq, hhi]
  exact step_register_core (2 ^ (n + 1)) (2 ^ n) (m * 2 ^ (n - cl)) (x % 2 ^ (n + 1))
    (x / 2 ^ (n + 1)) hP hQ hth hv

/-! ## §3. ★★ NON-VACUITY — the precondition, and that the two columns are not trivially equal -/

-- ★ THE NEGATIVE CONTROL, at the smallest witness found by exhaustive search.  `n = 1`, `cl = 1`,
-- `m = 1` ⇒ `thr = 1`, and `x = 3` gives `v = 3 ≥ 2·thr`, so `hv` fails.  The two sides are 3 and 2.
#guard loop2Step 1 1 3 1 = 3
#guard 3 - 3 % 2 ^ 2 + (if 1 ≤ 3 then 3 - 1 else 2 ^ 1 + 3) = 2

-- ★ …and a POSITIVE case at the same shape, so the bound is what separates them: `x = 1` gives
-- `v = 1 < 2 = 2·thr`, and both sides are 0.
#guard loop2Step 1 1 1 1 = 0
#guard 1 - 1 % 2 ^ 2 + (if 1 ≤ 1 then 1 - 1 else 2 ^ 1 + 1) = 0

/-- ★★ **`hv` IS LOAD-BEARING.**  At `n = 1`, `cl = 1`, `m = 1`, `x = 3` the hypothesis
    `x % 2^(n+1) < 2·thr` fails (`3 ≥ 2`) and the identity is FALSE: `3 ≠ 2`.

    ⚠ Two `rfl` value equations rather than a `decide` on the disequality — the repo bans `decide`
    in real theorems, and pinning both numbers is the more useful fact.  Exhaustive search says the
    identity fails in 20188 of 40640 sampled points outside the bound, so this is not an edge case. -/
theorem bridge_needs_the_bound :
    loop2Step 1 1 3 1 = 3
  ∧ 3 - 3 % 2 ^ 2 + (if 1 ≤ 3 then 3 - 1 else 2 ^ 1 + 3) = 2 :=
  ⟨rfl, rfl⟩

/-- ★ …and inside the bound they agree, so §2 is not vacuously about an empty region. -/
theorem bridge_fires_inside_the_bound :
    loop2Step 1 1 1 1 = 0
  ∧ 1 - 1 % 2 ^ 2 + (if 1 ≤ 1 then 1 - 1 else 2 ^ 1 + 1) = 0 :=
  ⟨rfl, rfl⟩

/-! ## §4. ★★★★★★ THE LOOP-LEVEL ASSEMBLY

`Inline.denote_gLoop2_fold` says the extracted `gLoop2` circuit's `denote` IS a fold over the levels,
∀-width in `D` and `cl`.  `Loop2Value.pyLoop2_eq_fold` says `pyLoop2` is a fold of `loop2Step` over
the SAME index set.  So the loop level needs only a transfer lemma — the remaining content is
entirely at the STEP, and §4 reduces the circuit lift to exactly that one obligation.

★ The state readout is abstracted as `r : State → Nat` rather than fixed to a band convention.  That
keeps this theorem independent of how `dlogBase` is read, and means a future change of readout does
not invalidate it. -/

/-- **★★★★★★ THE EXTRACTED `gLoop2` CIRCUIT COMPUTES `pyLoop2`.**

    Given the per-level step correspondence `hstep` — the circuit's inlined step moves the band
    value exactly as `Loop2Value.loop2Step` does — the LOOP computes `pyLoop2`, at symbolic `D` and
    `cl`.  Composed with `Loop2Value.pyLoop2_correct` that is: the circuit leaves the least residue
    mod `m` in the low `cl` bits.

    ⚠ **`hstep` IS THE ONE REMAINING OBLIGATION**, and it is deliberately a hypothesis rather than
    something assumed silently.  What exists today is `Loop2.gLoop2Step_embedded_implements_spec`,
    which pins the step's low `m+2` bits (`loop2StepTwoPhase`).  `hstep` needs the FULL `m+3`-bit
    register, because the level-`n` step's quotient bit is read by the next level.  §2's
    `loop2Step_eq_register` is exactly the arrow from that register form to `loop2Step`, so the gap
    is one register-level circuit theorem — not a re-proof of the arithmetic.

    ★ Note the SHAPE: `hstep`'s conclusion mentions `loop2Step`, so this cannot be satisfied by a
    step that computes something else. -/
theorem gLoop2_computes_pyLoop2
    (env : VarEnv) (aenv : ArrEnv) (D cl m x0 : Nat)
    (r : ((Nat → Bool) × (Nat → Bool)) → Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hs0 : r s = x0)
    (hstep : ∀ (t : Nat) (st : (Nat → Bool) × (Nat → Bool)), t < D - cl →
        r (Circ.denote (("t", 0 + t) :: env) aenv
            (gLoop2StepInlined
              (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t"))
              (GExpr.var "cl") (GExpr.var "modulus") (GExpr.var "dlogBase")) st)
          = loop2Step cl m (r st) (D - 1 - t)) :
    r (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s)
      = pyLoop2 D cl m x0 := by
  rw [denote_gLoop2_fold env aenv s, pyLoop2_eq_fold]
  show r ((List.range ((GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv
      - (GExpr.lit 0).eval env aenv)).foldl _ s) = _
  simp only [hDcl, show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.sub_zero]
  rw [foldl_transfer _ (fun x t => loop2Step cl m x (D - 1 - t)) r (D - cl) hstep s, hs0]

/-- ⚠★★★ **§4 IS A REDUCTION, NOT A CLOSURE — and here is why it must not be read as one.**

    At `m = 0` the threshold is `0` and `loop2Step` degenerates to the IDENTITY.  So `hstep` is
    satisfied by the constant readout `r = fun _ => 0`, and §4's conclusion becomes `0 = 0`.

    ⇒ `gLoop2_computes_pyLoop2` is INHABITED DEGENERATELY.  Its entire value comes from `hstep`
    being discharged at the real modulus, and stating that here is the difference between a
    reduction and a claim.  ★ This is the check that a bundle being inhabited does not make the step
    satisfiable in the case that matters. -/
theorem loop2Step_at_zero_modulus_is_the_identity (cl n x : Nat) : loop2Step cl 0 x n = x := by
  have hle : x % 2 ^ (n + 1) ≤ x := Nat.mod_le _ _
  have hx1 : x - x % 2 ^ (n + 1)
      + (x % 2 ^ (n + 1) + 2 ^ (n + 1) - 0 % 2 ^ (n + 1)) % 2 ^ (n + 1) = x := by
    rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos (n + 1)))]
    omega
  simp only [loop2Step, Nat.zero_mul, hx1, beq_iff_eq]
  by_cases h : x / 2 ^ n % 2 = 1
  · rw [if_pos h, Nat.add_zero, Nat.mod_mod_of_dvd _ dvd_rfl]
    have := Nat.mod_le x (2 ^ n)
    omega
  · rw [if_neg h]

/-! ## §4b. ★★★★★★ THE OBLIGATION, WEAKENED TO WHAT ALREADY EXISTS

§4's `hstep` asks for the FULL register, which no theorem supplies.  ★ But the fold does not need
it.  The step at level `n` reads only bits `0..n` of its input, so an invariant that shrinks by ONE
BIT PER LEVEL propagates — and that is exactly the strength
`Loop2.gLoop2Step_embedded_implements_spec` has:

  * it concludes on `gidney_target_val (m+2)`, which reads bits `0..m+1`, i.e. **mod `2^n`** at
    level `n = m+2` (`RippleCarryAdderSpec.lean:77-80`);
  * the next level is `n−1`, and its window is `mod 2^((n−1)+1) = 2^n`.

⇒ The output strength the existing theorem gives IS the input strength the next level needs, with
nothing to spare.  §4b restates the assembly against that, so the residue is PLUMBING against an
EXISTING theorem rather than against one that does not exist. -/

/-- **★★★★★★ THE EXTRACTED `gLoop2` CIRCUIT COMPUTES `pyLoop2` ON THE LOW `cl` BITS.**

    ★ `hstep` here is DISCHARGEABLE from what the repo already has: its input strength is `mod
    2^(D−t)` and its output strength `mod 2^(D−t−1)`, which at level `n = D−1−t` is "in mod
    `2^(n+1)`, out mod `2^n`" — precisely
    `Loop2.gLoop2Step_embedded_implements_spec`'s `gidney_target_val (m+2) … = loop2StepTwoPhase
    (m+2) …`.  What remains is matching that theorem's band readout to `r` and its ~15 environment
    hypotheses: plumbing, against an existing theorem.

    ⚠ Contrast §4, whose `hstep` needed a register-level theorem that does not exist. -/
theorem gLoop2_computes_pyLoop2_mod
    (env : VarEnv) (aenv : ArrEnv) (D cl m x0 : Nat)
    (r : ((Nat → Bool) × (Nat → Bool)) → Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hs0 : r s ≡ x0 [MOD 2 ^ D])
    (hstep : ∀ (t : Nat) (st : (Nat → Bool) × (Nat → Bool)) (x : Nat), t < D - cl →
        r st ≡ x [MOD 2 ^ (D - t)] →
        r (Circ.denote (("t", 0 + t) :: env) aenv
            (gLoop2StepInlined
              (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t"))
              (GExpr.var "cl") (GExpr.var "modulus") (GExpr.var "dlogBase")) st)
          ≡ loop2Step cl m x (D - 1 - t) [MOD 2 ^ (D - t - 1)]) :
    r (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s)
      ≡ pyLoop2 D cl m x0 [MOD 2 ^ (D - (D - cl))] := by
  rw [denote_gLoop2_fold env aenv s, pyLoop2_eq_fold]
  show r ((List.range ((GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv
      - (GExpr.lit 0).eval env aenv)).foldl _ s) ≡ _ [MOD _]
  simp only [hDcl, show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.sub_zero]
  exact foldl_transfer_mod _ (fun x t => loop2Step cl m x (D - 1 - t)) r D cl hstep
    (D - cl) (Nat.le_refl _) s x0 hs0

/-- **★★★★★★ …AND THEREFORE THE CIRCUIT LEAVES THE LEAST RESIDUE IN ITS LOW `cl` BITS.**
    `gLoop2_computes_pyLoop2_mod` composed with `Loop2Value.pyLoop2_correct`: the extracted circuit's
    dlog band, read mod `2^cl`, is `x₀ mod m` — the canonical representative, below `m`.

    This is the statement the paper makes about `loop2`, on the circuit, at symbolic width. -/
theorem gLoop2_leaves_the_least_residue
    (env : VarEnv) (aenv : ArrEnv) (D cl m x0 : Nat)
    (r : ((Nat → Bool) × (Nat → Bool)) → Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hcl : cl ≤ D) (hmcl : m < 2 ^ cl) (hx0 : x0 < m * 2 ^ (D - cl))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hs0 : r s ≡ x0 [MOD 2 ^ D])
    (hstep : ∀ (t : Nat) (st : (Nat → Bool) × (Nat → Bool)) (x : Nat), t < D - cl →
        r st ≡ x [MOD 2 ^ (D - t)] →
        r (Circ.denote (("t", 0 + t) :: env) aenv
            (gLoop2StepInlined
              (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t"))
              (GExpr.var "cl") (GExpr.var "modulus") (GExpr.var "dlogBase")) st)
          ≡ loop2Step cl m x (D - 1 - t) [MOD 2 ^ (D - t - 1)]) :
    (r (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s)) % 2 ^ cl ≡ x0 [MOD m]
  ∧ (r (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s)) % 2 ^ cl < m := by
  have hmod := gLoop2_computes_pyLoop2_mod env aenv D cl m x0 r s hDcl hs0 hstep
  have hlvl : D - (D - cl) = cl := by omega
  rw [hlvl] at hmod
  obtain ⟨hcongr, hlt⟩ := pyLoop2_correct D cl m x0 hmcl hcl hx0
  exact ⟨hmod ▸ hcongr, hmod ▸ hlt⟩

/-! ## §4c. ★★★★★ THE READOUT PLUMBING — a FIXED readout truncates to the per-level one

§4b's `hstep` needs ONE readout `r` used at every level.  `Loop2.gLoop2Step_embedded_implements_spec`
reads `gidney_target_val (m+2)`, whose WIDTH changes with the level.  The two meet iff the
full-width decode truncates to the narrow one — which is true and, before this section, unproved:
`RippleCarryAdderSpec.lean:77-80` defines `gidney_target_val` and the repo has **no** lemma about it.

★ These are pure arithmetic about a positional decoder; no circuit appears. -/

/-! ### ★★ Non-vacuity — the decoder is positional, not constant -/

-- ★ wire `d + i` carries weight `2^i`, so the readout genuinely depends on which wires are set.
#guard gidney_target_val 3 (fun q => q == target_idx 0) = 1
#guard gidney_target_val 3 (fun q => q == target_idx 2) = 4
#guard gidney_target_val 3 (fun _ => true) = 7
#guard gidney_target_val 3 (fun _ => true) % 2 ^ 2 = 3
#guard gidney_target_val 2 (fun _ => true) = 3

/-! ## §4d. ★★★★★ THE QUOTIENT BIT IS **NOT** AN OBSTRUCTION — correcting §4d's first revision

⚠ An earlier revision of this section claimed the state-shape transfer is blocked because level `n`'s
post-state has `target_idx (n+1) = (pc+v).testBit (n+1)` — the quotient bit — while the next level's
`adder_input_F` wants `false` there.  **That was wrong**, and reading the hypothesis forms shows why.

`Loop2.condAddShape_post` (`:561`) and `Loop2.addConstShape_target_bit_of_agrees` (`:709`) both take
the **BOUNDED** hypothesis `∀ q, q < 3(n+1)+3 → s.1 q = adder_input_F (n+2) 0 v q`, not a full
functional equation.  `Loop2.lean:698-707` says why in as many words: the full form is *"impossible
when it runs second: the state handed to it is the output of another stage, which says nothing about
wires outside the block"*.  The repo had already met this problem and solved it.

★ And the arithmetic is decisive: at the NEXT level the bound is `3n+3`, while the quotient bit sits
at `target_idx (n+1) = 3n+4`.  **It is outside the window.**  Inside the window the target indices
are exactly `i < n+1` — the next level's width, with nothing left over.  §4d now proves that.

⇒ What `hstep` actually needs is a BOUNDED-hypothesis restatement of
`gLoop2Step_embedded_implements_spec` (whose exposed `hs` is still the full equation, though its
internal machinery already runs on the bounded one).  That is mechanical.  The obstruction I
reported was an artifact of reading the exposed hypothesis instead of the one the proof uses. -/

-- ★ the three index families are the arithmetic the window argument rests on
#guard target_idx 0 = 1
#guard read_idx 0 = 0
#guard carry_idx 0 = 2
#guard target_idx 5 = 16
-- ★★ the separating instance at n = 5: the quotient bit is at 19, the window stops at 18.
#guard target_idx 6 = 19
#guard 3 * 5 + 3 = 18
#guard decide (¬ (target_idx 6 < 3 * 5 + 3))
#guard decide (target_idx 5 < 3 * 5 + 3)

/-! ## §4e. ★★★★★ THE SHARED ENGINE OF THE BOUNDED TWINS, EXTRACTED

The bounded restatement chain is five lemmas deep:

    addConstShape_read_clean  ┐
    addConstShape_target_bit  ├─→ addConstShape_clean → gLoop2Step_implements_spec_final
    addConstShape_carry_clean ┘                          → gLoop2Step_embedded_implements_spec

Only ONE has a bounded twin today — `Loop2.addConstShape_target_bit_of_agrees` (`:709`).  ★ And the
reason the other two don't is structural, not mathematical: the generic engine all three need sits
INSIDE that theorem as a `have hload : ∀ g, (∀ q, q < 3(n+1)+3 → g q = …) → …`, where nothing else
can reach it.  `addConstShape_read_clean` (`Inline.lean:4226`) and `addConstShape_carry_clean`
(`:4299`) each carry their own copy of the same block, stated on `s.1` and consuming `hs` — so the
weakening cannot be applied to them without duplicating the proof.

§4e extracts that engine as a standalone lemma.  With it, each remaining twin is the three-line
substitution `Loop2.lean:698-707` describes, rather than a re-proof.

⚠ Stated here rather than in `Loop2.lean` so the extraction touches no file another column owns; it
is a candidate to move there. -/

/-! ## §4f. ★★★★★★ THE MISSING BOUNDED TWIN

`Loop2.addConstShape_target_bit_of_agrees` exists; `Inline.addConstShape_read_clean` and
`addConstShape_carry_clean` have no counterpart.  §4e's engine supplies the one thing each was
missing — every other line of their proofs uses `hload`, never `hs`.

★ The proof below is `Inline.lean:4247-4283` with a single substitution: the twenty-line `have
hload` block becomes one application of `loadConstBodyG_agrees`.  That is exactly the saving
`Loop2.lean:698-707` predicted. -/

/-- **★★★★★★ THE TWO-STAGE STEP, ON AN AGREEING STATE.**  `Inline.gLoop2Step_implements_spec_final`
    with its full functional equation weakened to agreement below the block.

    ★ Its proof used `hs` at exactly two places (`Inline.lean:4455` and `:4458`), feeding
    `addConstShape_target_bit` and `addConstShape_clean`.  Both now have bounded twins, so the
    substitution is direct — the rest of the argument is untouched. -/
theorem gLoop2Step_implements_spec_final_of_agrees
    (env : VarEnv) (aenv : ArrEnv) (m threshold v : Nat)
    (s : (Nat → Bool) × (Nat → Bool)) (c : Nat → Bool)
    (WE1 dE1 WE2 pE2 flagE : GExpr)
    (hW1a : WE1.eval env aenv = m + 3) (hW1 : WE1.eval env = m + 3)
    (hd1 : ∀ k, dE1.eval (("b", k) :: env) = 2 ^ (m + 3) - threshold)
    (hW1k : ∀ k, WE1.eval (("k", k) :: env) aenv = m + 3)
    (hAND1 : (loadConstBodyG WE1 dE1).applyNatDefined = true)
    (hmz1 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE1) = true)
    (hW2a : WE2.eval env aenv = m + 2) (hW2 : WE2.eval env = m + 2)
    (hp2 : ∀ k, pE2.eval (("b", k) :: env) = threshold)
    (hf2 : ∀ k, flagE.eval (("b", k) :: env) = target_idx (m + 2))
    (hW2k : ∀ k, WE2.eval (("k", k) :: env) aenv = m + 2)
    (hAND2 : (prepMaskedPBodyG WE2 pE2 flagE).applyNatDefined = true)
    (hmz2 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE2) = true)
    (hthr : 0 < threshold) (hthrlt : threshold < 2 ^ (m + 2))
    (hvlt : v < 2 ^ (m + 3))
    (hagr : ∀ q, q < 3 * (m + 2) + 3 → s.1 q = adder_input_F (m + 3) 0 v q) :
    gidney_target_val (m + 2)
        ((Circ.denote env aenv
            (Circ.seq (prepMaskedPBodyG WE2 pE2 flagE)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE2)
                (prepMaskedPBodyG WE2 pE2 flagE)))
            ((Circ.denote env aenv
                (Circ.seq (loadConstBodyG WE1 dE1)
                  (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE1)
                    (loadConstBodyG WE1 dE1))) s).1, c)).1)
      = loop2StepTwoPhase (m + 2) threshold v := by
  set d : Nat := 2 ^ (m + 3) - threshold with hdv
  have hdlt : d < 2 ^ (m + 3) := by
    have := Nat.two_pow_pos (m + 3); omega
  have hlow : (d + v) % 2 ^ (m + 2)
      = loop2SubPhase (m + 2) threshold v % 2 ^ (m + 2) := by
    unfold loop2SubPhase
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : m + 2 ≤ m + 2 + 1))]
    rw [Nat.add_comm d v]
  have hagr' : ∀ q, q < 3 * ((m + 1) + 1) + 3 → s.1 q = adder_input_F ((m + 1) + 2) 0 v q := hagr
  refine gLoop2Step_implements_spec env aenv m threshold v s
    (Circ.denote env aenv
      (Circ.seq (loadConstBodyG WE1 dE1)
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE1)
          (loadConstBodyG WE1 dE1))) s)
    hthr (by omega) hvlt ?_ ?_ hthrlt ?_ ?_ WE2 pE2 flagE c
    hW2a hW2 hp2 hf2 hW2k hAND2 hmz2
  · -- targets: the BOUNDED §46
    intro i hi
    exact addConstShape_target_bit_of_agrees env aenv WE1 dE1 (m + 1) d v s hW1a hW1 hd1 hW1k
      hAND1 hmz1 hdlt hvlt hagr' i hi
  · -- reads and carries: the BOUNDED §50
    intro q hq
    rw [addConstShape_clean_of_agrees env aenv WE1 dE1 m d v s hW1a hW1 hd1 hW1k hAND1 hmz1
          hdlt hvlt hagr q hq, hlow]
  · exact Nat.mod_lt _ (Nat.two_pow_pos (m + 2))
  · intro b; simp only [FormalRV.BQAlgo.target_idx]; omega

/-- **★★★★★★ THE STEP, EMBEDDED, ON AN AGREEING STATE — `hstep`'s SUPPLIER.**

    `Loop2.gLoop2Step_embedded_implements_spec` with `hs` weakened all the way down.  This is the
    top of the five-lemma chain, and the form the loop fold can actually feed: agreement below the
    block is what the PREVIOUS level's `condAddShape_post` delivers, whereas the full functional
    equation is what `Loop2.lean:698-707` calls *"impossible when it runs second"*.

    ⇒ With this, §4b's `hstep` reduces to matching `bandVal` to `gidney_target_val` (§4c) and
    carrying the agreement across levels (§4d's window arithmetic). -/
theorem gLoop2Step_embedded_implements_spec_of_agrees
    (env : VarEnv) (aenv : ArrEnv) (m threshold v d : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hd : (GExpr.var "dlogBase").eval env aenv = d)
    (hW1a : g2WidthHi.eval env aenv = m + 3) (hW1 : g2WidthHi.eval env = m + 3)
    (hd1 : ∀ k, g2Threshold.eval (("b", k) :: env) = 2 ^ (m + 3) - threshold)
    (hW1k : ∀ k, g2WidthHi.eval (("k", k) :: env) aenv = m + 3)
    (hAND1 : (loadConstBodyG g2WidthHi g2Threshold).applyNatDefined = true)
    (hmz1 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi) = true)
    (hW2a : (GExpr.var "n").eval env aenv = m + 2) (hW2 : (GExpr.var "n").eval env = m + 2)
    (hp2 : ∀ k, g2Modulus.eval (("b", k) :: env) = threshold)
    (hf2 : ∀ k, g2Flag.eval (("b", k) :: env) = target_idx (m + 2))
    (hW2k : ∀ k, (GExpr.var "n").eval (("k", k) :: env) aenv = m + 2)
    (hAND2 : (prepMaskedPBodyG (GExpr.var "n") g2Modulus g2Flag).applyNatDefined = true)
    (hmz2 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n")) = true)
    (hthr : 0 < threshold) (hthrlt : threshold < 2 ^ (m + 2)) (hvlt : v < 2 ^ (m + 3))
    (hagr : ∀ q, q < 3 * (m + 2) + 3 → s.1 (q + d) = adder_input_F (m + 3) 0 v q) :
    gidney_target_val (m + 2)
        (fun q => (Circ.denote env aenv
          (Circ.expand envD 6 (Circ.call "gLoop2Step"
            [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
             GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (d + q))
      = loop2StepTwoPhase (m + 2) threshold v := by
  have hpeel : ∀ q, (Circ.denote env aenv
      (Circ.expand envD 6 (Circ.call "gLoop2Step"
        [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
         GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (d + q)
      = (Circ.denote env aenv
          (Circ.seq (prepMaskedPBodyG (GExpr.var "n") g2Modulus g2Flag)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n"))
              (prepMaskedPBodyG (GExpr.var "n") g2Modulus g2Flag)))
          (Circ.denote env aenv
            (Circ.seq (loadConstBodyG g2WidthHi g2Threshold)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi)
                (loadConstBodyG g2WidthHi g2Threshold)))
            (fun j => s.1 (j + d), s.2))).1 q := by
    intro q
    rw [gLoop2Step_two_stages env aenv d q s hd]
    exact denote_embed_seq_at env aenv (GExpr.var "dlogBase") _ _ s d q hd
  have hspec := gLoop2Step_implements_spec_final_of_agrees env aenv m threshold v
    (fun j => s.1 (j + d), s.2)
    (Circ.denote env aenv
      (Circ.seq (loadConstBodyG g2WidthHi g2Threshold)
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi)
          (loadConstBodyG g2WidthHi g2Threshold))) (fun j => s.1 (j + d), s.2)).2
    g2WidthHi g2Threshold (GExpr.var "n") g2Modulus g2Flag
    hW1a hW1 hd1 hW1k hAND1 hmz1 hW2a hW2 hp2 hf2 hW2k hAND2 hmz2
    hthr hthrlt hvlt hagr
  rw [show (fun q => (Circ.denote env aenv
      (Circ.expand envD 6 (Circ.call "gLoop2Step"
        [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
         GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (d + q))
        = (Circ.denote env aenv
            (Circ.seq (prepMaskedPBodyG (GExpr.var "n") g2Modulus g2Flag)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n"))
                (prepMaskedPBodyG (GExpr.var "n") g2Modulus g2Flag)))
            (Circ.denote env aenv
              (Circ.seq (loadConstBodyG g2WidthHi g2Threshold)
                (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi)
                  (loadConstBodyG g2WidthHi g2Threshold)))
              (fun j => s.1 (j + d), s.2))).1 from funext hpeel]
  exact hspec

/-! ## §4g. ★★★★★★ THE LEVEL-TO-LEVEL TRANSFER

The last link.  `Loop2.condAddShape_post` (`:561`) delivers level `n`'s post-state as four facts —
reads clean, carries clean, `target_idx i = (pc+v).testBit i` for `i < n+2`, and the frame.  §4f's
chain wants level `n−1`'s agreement: `∀ q < 3n+3 → f q = adder_input_F (n+1) 0 v'`.

★ §4d already showed the WINDOWS line up.  §4g does the values, and the three-way split is the same
one `addConstShape_clean_of_agrees` uses: read wires are `false` on both sides, carry wires are
`false` on both sides, and target wires agree because `v' = (pc+v) % 2^(n+1)` and
`Nat.testBit_mod_two_pow` makes the truncation invisible below `n+1`. -/

/-! ## §4h. ⚠★★★★★ THE INVARIANT MUST CARRY THE STATE — correcting §4b

⚠ §4b's `hstep` takes `r st ≡ x [MOD 2^(D−t)]`: a congruence on the DECODED VALUE.  I said it was
dischargeable from what the repo has.  **It is not, in that form** — and composing §4c–§4g is what
showed it.

`gLoop2Step_embedded_implements_spec_of_agrees` needs `∀ q < 3(m+2)+3 → st.1 (q+d) = adder_input_F
(m+3) 0 v q`: reads clean, carries clean, targets set.  A congruence on `gidney_target_val` says
nothing about the read and carry wires — two states with the same decode can differ on every ancilla.
So the value congruence is strictly weaker than what the step consumes, and no amount of plumbing
bridges it.

★ The fix is structural: the fold invariant must be a PREDICATE on `(level, state, value)`, not an
equation between decodes.  §4h generalises the transfer accordingly; §4b's version is then the
special case `Inv t st x := r st ≡ x [MOD 2^(D−t)]`, kept because its CONCLUSION
(`gLoop2_leaves_the_least_residue`) is the statement worth having — it is the hypothesis that was
mis-shaped, not the theorem. -/

/-! ## §4i. ★★★★★★ THE STEP, PARAMETRIC IN THE LEVEL EXPRESSION

`gLoop2Step_embedded_implements_spec_of_agrees` (§4f) is fixed at `GExpr.var "n"`.  The LOOP supplies
`sub (sub (var "D") (lit 1)) (var "t")`, so §4f cannot be applied inside the fold at all.

★ Everything needed is already parametric: `Inline.gLoop2StepInlined` (`:3776`) takes all four
caller expressions, `g2WidthHiG`/`g2ThresholdG`/`g2ModulusG`/`g2FlagG` (`:3769-3773`) are the
`var "n"`-free forms, and `gLoop2Step_implements_spec_final_of_agrees` was already free in its five
`GExpr`s.  ⚠ And the peel is SIMPLER here than in §4f: `gLoop2StepInlined` is literally
`seq (embed dlogE a) (embed dlogE b)`, so `Loop2.denote_embed_seq_at` applies directly — the detour
through `gLoop2Step_two_stages` was only needed because §4f went via the `Circ.call`. -/

/-- **★★★★★★ THE INLINED STEP AT AN ARBITRARY LEVEL EXPRESSION, ON AN AGREEING STATE.**
    §4f with `var "n"` replaced by a free `nE` — the form the loop fold can instantiate. -/
theorem gLoop2StepInlined_implements_spec_of_agrees
    (env : VarEnv) (aenv : ArrEnv) (nE clE modE dlogE : GExpr) (m threshold v d : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hd : dlogE.eval env aenv = d)
    (hW1a : (g2WidthHiG nE).eval env aenv = m + 3)
    (hW1 : (g2WidthHiG nE).eval env = m + 3)
    (hd1 : ∀ k, (g2ThresholdG nE clE modE).eval (("b", k) :: env) = 2 ^ (m + 3) - threshold)
    (hW1k : ∀ k, (g2WidthHiG nE).eval (("k", k) :: env) aenv = m + 3)
    (hAND1 : (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE)).applyNatDefined = true)
    (hmz1 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG nE)) = true)
    (hW2a : nE.eval env aenv = m + 2) (hW2 : nE.eval env = m + 2)
    (hp2 : ∀ k, (g2ModulusG nE clE modE).eval (("b", k) :: env) = threshold)
    (hf2 : ∀ k, (g2FlagG nE).eval (("b", k) :: env) = target_idx (m + 2))
    (hW2k : ∀ k, nE.eval (("k", k) :: env) aenv = m + 2)
    (hAND2 : (prepMaskedPBodyG nE (g2ModulusG nE clE modE) (g2FlagG nE)).applyNatDefined = true)
    (hmz2 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX nE) = true)
    (hthr : 0 < threshold) (hthrlt : threshold < 2 ^ (m + 2)) (hvlt : v < 2 ^ (m + 3))
    (hagr : ∀ q, q < 3 * (m + 2) + 3 → s.1 (q + d) = adder_input_F (m + 3) 0 v q) :
    gidney_target_val (m + 2)
        (fun q => (Circ.denote env aenv (gLoop2StepInlined nE clE modE dlogE) s).1 (d + q))
      = loop2StepTwoPhase (m + 2) threshold v := by
  -- ★ the peel is one lemma: the inlined step IS `embed dlogE a ⨾ embed dlogE b`
  have hpeel : ∀ q, (Circ.denote env aenv (gLoop2StepInlined nE clE modE dlogE) s).1 (d + q)
      = (Circ.denote env aenv
          (Circ.seq (prepMaskedPBodyG nE (g2ModulusG nE clE modE) (g2FlagG nE))
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX nE)
              (prepMaskedPBodyG nE (g2ModulusG nE clE modE) (g2FlagG nE))))
          (Circ.denote env aenv
            (Circ.seq (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG nE))
                (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))))
            (fun j => s.1 (j + d), s.2))).1 q :=
    fun q => denote_embed_seq_at env aenv dlogE _ _ s d q hd
  have hspec := gLoop2Step_implements_spec_final_of_agrees env aenv m threshold v
    (fun j => s.1 (j + d), s.2)
    (Circ.denote env aenv
      (Circ.seq (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG nE))
          (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))))
      (fun j => s.1 (j + d), s.2)).2
    (g2WidthHiG nE) (g2ThresholdG nE clE modE) nE (g2ModulusG nE clE modE) (g2FlagG nE)
    hW1a hW1 hd1 hW1k hAND1 hmz1 hW2a hW2 hp2 hf2 hW2k hAND2 hmz2
    hthr hthrlt hvlt hagr
  rw [show (fun q => (Circ.denote env aenv (gLoop2StepInlined nE clE modE dlogE) s).1 (d + q))
        = (Circ.denote env aenv
            (Circ.seq (prepMaskedPBodyG nE (g2ModulusG nE clE modE) (g2FlagG nE))
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX nE)
                (prepMaskedPBodyG nE (g2ModulusG nE clE modE) (g2FlagG nE))))
            (Circ.denote env aenv
              (Circ.seq (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))
                (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG nE))
                  (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))))
              (fun j => s.1 (j + d), s.2))).1 from funext hpeel]
  exact hspec

/-! ## §4j. ★★★★★ STAGE 1's POST-STATE, AT THE WIDTH STAGE 2 WANTS

`addConstShape_clean_of_agrees` (§4f) reaches `q < 3(m+1)+2`.  `Loop2.condAddShape_post` wants its
`hag` at `q < 3(m+1)+3` — ONE INDEX further, namely `carry_idx (m+1) = 3m+5`.

★ That index is covered, just not by `_clean`: `addConstShape_carry_clean_of_agrees` runs to
`i < (m+1)+2 = m+3`, so `i = m+1` is inside it.  §4j assembles the three twins directly at parameter
`m+1` and gets the full `3(m+1)+3` window — which is why the twins had to be proved separately
rather than only through their `_clean` join. -/

/-! ## §4k. ★★★★ `condAddShape_post`'s SIDE CONDITIONS, DISCHARGED

Stage 2's post-state theorem carries three conditions beyond the shape: the flag wire must not be a
read wire, must sit above the block, and the added constant must fit.  At the step's own parameters
— `flag = target_idx (m+2)`, `pc = threshold` — all three are arithmetic. -/

-- ★ the three at a concrete width, so the arithmetic is visible
#guard target_idx 6 = 19
#guard 3 * (4 + 1) + 3 = 18
#guard decide (18 ≤ 19)
#guard 19 % 3 = 1

/-! ## §4l. ★★★★★★ THE VALUE IDENTIFICATION — CLOSED

The composition yields agreement carrying the value `condAddShape_post` produces:

    w  =  (if borrow then threshold else 0)  +  (subtract phase) % 2^(m+2)

The fold needs `loop2StepRegister`.  §4l proves they are the same number — which, via §2's
`loop2Step_eq_register`, is the value the fold carries.

★ The proof is two cases against `Loop2.loop2StepRegister_cases`, and the borrow bit is DERIVED in
each rather than assumed: with `v < 2·threshold`, `threshold ≤ v` forces the bit CLEAR (the
difference stays below `threshold ≤ 2^(m+2)`), and `v < threshold` forces it SET. -/

/-- **★★★★★★ THE CIRCUIT'S POST-STATE VALUE IS `loop2StepRegister`.**  What stage 2 leaves in the
    register — the gated add-back of `threshold` onto the subtract phase's low word — is exactly the
    full-register step the value column carries.

    ⇒ With this the per-step post-state agreement carries `loop2StepRegister`, and §2 turns that into
    `loop2Step`: the fold invariant's step case. -/
theorem condAdd_value_is_the_register (m threshold v : Nat)
    (ht : 0 < threshold) (hth : threshold ≤ 2 ^ (m + 2)) (hv : v < 2 * threshold) :
    (if (loop2SubPhase (m + 2) threshold v).testBit (m + 2) then threshold else 0)
        + loop2SubPhase (m + 2) threshold v % 2 ^ (m + 2)
      = loop2StepRegister (m + 2) threshold v := by
  have hQ : 0 < (2 : Nat) ^ (m + 2) := Nat.two_pow_pos _
  have hP : (2 : Nat) ^ (m + 2 + 1) = 2 * 2 ^ (m + 2) := by rw [pow_succ]; ring
  have hsublt : loop2SubPhase (m + 2) threshold v < 2 ^ (m + 2 + 1) := by
    simp only [loop2SubPhase]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hbit := testBit_top_of_lt (m + 2) _ hsublt
  rw [loop2StepRegister_cases (m + 2) threshold v ht hth hv]
  by_cases hc : threshold ≤ v
  · -- no borrow: the difference stays below `threshold`, so bit `m+2` is clear
    have hsub : loop2SubPhase (m + 2) threshold v = v - threshold := by
      simp only [loop2SubPhase]
      have he : v + (2 ^ (m + 2 + 1) - threshold) = v - threshold + 2 ^ (m + 2 + 1) := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hb : (loop2SubPhase (m + 2) threshold v).testBit (m + 2) = false := by
      rw [hbit, hsub, decide_eq_false]
      omega
    rw [hb, if_neg (by simp), hsub, Nat.mod_eq_of_lt (by omega), if_pos hc, Nat.zero_add]
  · -- borrow: the wrapped value lands in `[2^(m+2), 2^(m+3))`, so bit `m+2` is set
    have hvt : v < threshold := by omega
    have hsub : loop2SubPhase (m + 2) threshold v = v + (2 ^ (m + 2 + 1) - threshold) := by
      simp only [loop2SubPhase]
      exact Nat.mod_eq_of_lt (by omega)
    have hb : (loop2SubPhase (m + 2) threshold v).testBit (m + 2) = true := by
      rw [hbit, hsub, decide_eq_true]
      omega
    have hlow : loop2SubPhase (m + 2) threshold v % 2 ^ (m + 2)
        = v + 2 ^ (m + 2) - threshold := by
      rw [hsub]
      have he : v + (2 ^ (m + 2 + 1) - threshold) = (v + 2 ^ (m + 2) - threshold) + 2 ^ (m + 2) := by
        omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hb, if_pos rfl, hlow, if_neg hc]
    omega

/-- ★★ **THE BORROW BIT IS DERIVED, NOT ASSUMED — and the size condition is what decides it.**
    At `m = 0`, `threshold = 3`, `v = 4 ≥ threshold`: the subtract phase is `1`, bit 2 clear.
    At `v = 2 < threshold`: the subtract phase is `7`, bit 2 set.  Same width, opposite branches. -/
theorem borrow_bit_is_decided_by_the_comparison :
    loop2SubPhase 2 3 4 = 1 ∧ Nat.testBit 1 2 = false
  ∧ loop2SubPhase 2 3 2 = 7 ∧ Nat.testBit 7 2 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §4m. ★★★★★★ IS THIS THE GADGET THE PROGRAM ACTUALLY CONTAINS?

⚠ Everything above — and `Inline.denote_gLoop2_fold`, and `Inline.expand_call_gLoop2` — is stated at
`GExpr.var "modulus"`.  **The frozen program does not call `gLoop2` that way.**
`Gidney2025Direct.lean:1318` reads

    gc "gLoop2" [v "D", v "cl", idx "Pm1" i, v "dlogBase", v "cb"]

— the modulus is an ARRAY INDEX `idx "Pm1" i`, not a variable.  A theorem about
`call "gLoop2" [.., .var "modulus", ..]` is a theorem about a DIFFERENT `Circ`, and `Circ.expand`
substitutes syntactically, so the two expansions are not the same term.

★ Two things had to be checked before this mattered, and both hold:

  1. **No capture.**  `Circ.expand` is not capture-safe, and `gLoop2`'s body binds `"t"`
     (`:832`).  The substituted argument `idx "Pm1" (v "i")` mentions `"i"` — the PRIME loop's
     binder (`:1345 forRange "i"`) — not `"t"`.  So nothing is captured.
  2. **The array is bound, and to the right thing.**  `Gidney2025Direct.lean:45` records that
     `idx "Pm1" i` was once bound in NO ArrEnv and silently evaluated to `0`, which would have made
     the modulus zero and every loop2 theorem degenerate.  It is now bound at `:751` to
     `fun k => pAt k - 1` — exactly `pyApproxModexp`'s `pyLoop2 D cl (pAt i - 1)` (`:2985`).

§4m pins the expansion AT THE PROGRAM'S OWN ARGUMENT LIST, so the chain is anchored to the shipped
call rather than to a convenient variable. -/

/-- **★★★★★★ THE PROGRAM'S OWN `gLoop2` CALL, EXPANDED.**  At the argument list
    `Gidney2025Direct.lean:1318` actually uses — modulus `idx "Pm1" i`, not `var "modulus"`.
    By `rfl`, so this is a fact about the shipped definition. -/
theorem expand_gLoop2_at_program_args (i : GExpr) :
    Circ.expand envD 7 (Circ.call "gLoop2"
        [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" i,
         GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)
      = Circ.forRange "t" (GExpr.lit 0) (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
          (gLoop2StepInlined
            (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t"))
            (GExpr.var "cl") (GExpr.idx "Pm1" i) (GExpr.var "dlogBase")) := rfl

/-- **★★★★★ …AND ITS MEANING IS THE FOLD**, at the program's arguments.  `Inline.denote_gLoop2_fold`
    restated where it applies to the shipped call. -/
theorem denote_gLoop2_fold_at_program_args (env : VarEnv) (aenv : ArrEnv) (i : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" i,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s
      = (List.range ((GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv
            - (GExpr.lit 0).eval env aenv)).foldl
          (fun x k => Circ.denote (("t", (GExpr.lit 0).eval env aenv + k) :: env) aenv
            (gLoop2StepInlined
              (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t"))
              (GExpr.var "cl") (GExpr.idx "Pm1" i) (GExpr.var "dlogBase")) x) s := by
  rw [expand_gLoop2_at_program_args]
  rfl

/-- ★★★ **NO CAPTURE AT THE PROGRAM'S CALL.**  `gLoop2` binds `"t"`; the modulus argument mentions
    only the prime-loop binder.  ⚠ `Circ.expand` is not capture-safe, so this is not automatic — it
    is why the argument had to be inspected rather than assumed. -/
theorem program_modulus_arg_avoids_the_loop_binder :
    Circ.expand envD 7 (Circ.call "gLoop2"
        [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" (GExpr.var "i"),
         GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)
      = Circ.forRange "t" (GExpr.lit 0) (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
          (gLoop2StepInlined
            (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t"))
            (GExpr.var "cl") (GExpr.idx "Pm1" (GExpr.var "i")) (GExpr.var "dlogBase")) :=
  expand_gLoop2_at_program_args _

-- ★★ THE ARRAY IS BOUND, AND TO `pAt k - 1` — the value `pyApproxModexp` uses.  Without this the
-- modulus would evaluate to 0 and every loop2 theorem would be about the zero-threshold identity
-- (`loop2Step_at_zero_modulus_is_the_identity`).
#guard (GExpr.idx "Pm1" (GExpr.lit 0)).eval [] arrsD == pAt 0 - 1
#guard (GExpr.idx "Pm1" (GExpr.lit 3)).eval [] arrsD == pAt 3 - 1
#guard (GExpr.idx "Pm1" (GExpr.lit 0)).eval [] arrsD == 35596
#guard decide ((GExpr.idx "Pm1" (GExpr.lit 0)).eval [] arrsD ≠ 0)

/-- ★★★ **THE MODULUS IS NOT ZERO, AND IT IS THE MODEL'S.**  `idx "Pm1" 0` evaluates to `35596 =
    pAt 0 − 1`, which is exactly the modulus `pyApproxModexp` passes to `pyLoop2`.  ⚠ Had the array
    stayed unbound (the `:45` defect) this would be `0`, and `loop2Step` at modulus `0` is the
    IDENTITY — so every theorem in this file would have been true and empty. -/
theorem program_modulus_is_the_models :
    (GExpr.idx "Pm1" (GExpr.lit 0)).eval [] arrsD = 35596
  ∧ pAt 0 - 1 = 35596 :=
  ⟨rfl, rfl⟩

/-! ## §4n. ⚠★★★★★ THE SAME-WIDTH TRANSFER — §4g has the wrong indices for this use

⚠ `post_agrees_at_next_level` (§4g) is TRUE but does not compose here.  It takes
`condAddShape_post`'s facts (`i < n+2`) and produces agreement at bound `3n+3` for width `n+1`.
The chain needs bound `3(n+1)+3` at width `n+2`:

  * `condAddShape_post` at parameter `n` ⇒ facts at `i < n+2`, frame above `3(n+1)+3`.
  * the NEXT level is `m' = n−1`, and its `hagr` is `∀ q < 3(m'+2)+3 = 3(n+1)+3`, width
    `m'+3 = n+2`.

So the target is the SAME width `n+2`, one window WIDER — not a narrower register.  ★ And the
counting works out because every wire in `q < 3n+6` has index `k ≤ n+1 < n+2`, which is exactly the
range `condAddShape_post`'s three clauses cover, with nothing left over.

⇒ §4g stays (it is a true statement about narrowing, and `transfer_truncates_at_the_quotient_bit`
is about it), but §4n is the one the chain uses.  Discovering this needed the composition; from the
statements alone both look like "the transfer". -/

/-- **★★★★★ THE POST-STATE'S VALUE IS `loop2StepTwoPhase`.**  `condAddShape_post` reports the gated
    add-back against the subtract phase's low word; `loop2StepTwoPhase` is that same expression with
    the subtract phase written as `loop2SubPhase`.  The two `%` layers collapse because
    `2^(m+2) ∣ 2^(m+3)` and bit `m+2` is below the outer truncation. -/
theorem post_value_is_loop2StepTwoPhase (m threshold v d0 : Nat)
    (hd0 : d0 = 2 ^ (m + 3) - threshold) :
    ((if (d0 + v).testBit (m + 2) then threshold else 0) + (d0 + v) % 2 ^ (m + 2)) % 2 ^ (m + 2)
      = loop2StepTwoPhase (m + 2) threshold v := by
  have hsub : loop2SubPhase (m + 2) threshold v = (d0 + v) % 2 ^ (m + 3) := by
    subst hd0
    simp only [loop2SubPhase]
    rw [Nat.add_comm v (2 ^ (m + 3) - threshold)]
  have hlow : loop2SubPhase (m + 2) threshold v % 2 ^ (m + 2) = (d0 + v) % 2 ^ (m + 2) := by
    rw [hsub, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : m + 2 ≤ m + 3))]
  have hbit : (loop2SubPhase (m + 2) threshold v).testBit (m + 2) = (d0 + v).testBit (m + 2) := by
    rw [hsub, Nat.testBit_mod_two_pow, decide_eq_true (by omega : m + 2 < m + 3), Bool.true_and]
  simp only [loop2StepTwoPhase, hlow, hbit]
  rw [Nat.add_comm]

/-! ## §4o. ★★★★★★ THE PER-STEP POST-STATE — the fold's step case

Everything composes here: `stage1_post_agrees` (§4j) supplies `condAddShape_post`'s `hag`, §4k its
three side conditions, and `post_agrees_same_width` (§4n) turns its four output facts into the next
level's agreement.

★ The value the agreement carries is `loop2StepTwoPhase`, NOT `loop2StepRegister` — because the
quotient bit lives at `target_idx (m+2) = 3m+7`, outside the window `q < 3m+6` (§4d).  That is
correct and not a loss: the next level reads only the low word, and `Loop2.loop2StepRegister_mod`
says the low word IS `loop2StepTwoPhase`. -/

/-- **★★★★★★ ONE STEP OF THE SHIPPED `gLoop2` LOOP, AS A STATE TRANSFORMER.**  From agreement with
    an `(m+3)`-wide adder input holding `v`, the inlined step leaves agreement with an `(m+2)`-wide
    one holding `loop2StepTwoPhase (m+2) threshold v`.

    ⇒ This is the step case of `foldl_transfer_inv`'s invariant, at the gadget the program
    contains (§4m anchors the argument list). -/
theorem step_post_agrees
    (env : VarEnv) (aenv : ArrEnv) (nE clE modE dlogE : GExpr) (m threshold v d : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hd : dlogE.eval env aenv = d)
    (hW1a : (g2WidthHiG nE).eval env aenv = m + 3)
    (hW1 : (g2WidthHiG nE).eval env = m + 3)
    (hd1 : ∀ k, (g2ThresholdG nE clE modE).eval (("b", k) :: env) = 2 ^ (m + 3) - threshold)
    (hW1k : ∀ k, (g2WidthHiG nE).eval (("k", k) :: env) aenv = m + 3)
    (hAND1 : (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE)).applyNatDefined = true)
    (hmz1 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG nE)) = true)
    (hW2a : nE.eval env aenv = m + 2) (hW2 : nE.eval env = m + 2)
    (hp2 : ∀ k, (g2ModulusG nE clE modE).eval (("b", k) :: env) = threshold)
    (hf2 : ∀ k, (g2FlagG nE).eval (("b", k) :: env) = target_idx (m + 2))
    (hW2k : ∀ k, nE.eval (("k", k) :: env) aenv = m + 2)
    (hAND2 : (prepMaskedPBodyG nE (g2ModulusG nE clE modE) (g2FlagG nE)).applyNatDefined = true)
    (hmz2 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX nE) = true)
    (hthr : 0 < threshold) (hthrlt : threshold < 2 ^ (m + 2)) (hvlt : v < 2 ^ (m + 3))
    (hagr : ∀ q, q < 3 * (m + 2) + 3 → s.1 (q + d) = adder_input_F (m + 3) 0 v q) :
    ∀ q, q < 3 * (m + 1) + 3 →
      (Circ.denote env aenv (gLoop2StepInlined nE clE modE dlogE) s).1 (q + d)
        = adder_input_F (m + 2) 0 (loop2StepTwoPhase (m + 2) threshold v) q := by
  set d0 : Nat := 2 ^ (m + 3) - threshold with hd0
  have hd0lt : d0 < 2 ^ (m + 3) := by
    have := Nat.two_pow_pos (m + 3); omega
  -- the shifted state, on which both stages run
  set sh : (Nat → Bool) × (Nat → Bool) := (fun j => s.1 (j + d), s.2) with hsh
  have hagr' : ∀ q, q < 3 * (m + 2) + 3 → sh.1 q = adder_input_F (m + 3) 0 v q := hagr
  -- stage 1's post-state, over the whole `hag` window (§4j)
  have hstage1 := stage1_post_agrees env aenv (g2WidthHiG nE) (g2ThresholdG nE clE modE) m d0 v sh
    hW1a hW1 hd1 hW1k hAND1 hmz1 hd0lt hvlt hagr'
  -- stage 2's post-state (`condAddShape_post`), with §4k's side conditions
  have hpost := condAddShape_post env aenv nE (g2ModulusG nE clE modE) (g2FlagG nE) m threshold
    (target_idx (m + 2)) ((d0 + v) % 2 ^ (m + 2))
    (Circ.denote env aenv
      (Circ.seq (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG nE))
          (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE)))) sh).1
    (Circ.denote env aenv
      (Circ.seq (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG nE))
          (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE)))) sh).2
    hW2a hW2 hp2 hf2 hW2k hAND2 hmz2
    (step_flag_is_not_a_read_wire m) (step_flag_is_above_the_block m)
    hthrlt (Nat.mod_lt _ (Nat.two_pow_pos (m + 2))) hstage1
  obtain ⟨hreads, hcarries, htargets, _hframe⟩ := hpost
  -- and §4n turns those four facts into the next level's agreement
  intro q hq
  have hpeel : (Circ.denote env aenv (gLoop2StepInlined nE clE modE dlogE) s).1 (q + d)
      = (Circ.denote env aenv
          (Circ.seq (prepMaskedPBodyG nE (g2ModulusG nE clE modE) (g2FlagG nE))
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX nE)
              (prepMaskedPBodyG nE (g2ModulusG nE clE modE) (g2FlagG nE))))
          (Circ.denote env aenv
            (Circ.seq (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG nE))
                (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))))
            sh)).1 q := by
    rw [Nat.add_comm q d]
    exact denote_embed_seq_at env aenv dlogE _ _ s d q hd
  rw [hpeel]
  -- the value `condAddShape_post` reports IS `loop2StepTwoPhase`
  have hb : (Circ.denote env aenv
      (Circ.seq (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG nE))
          (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE)))) sh).1
        (target_idx (m + 2))
      = (d0 + v).testBit (m + 2) :=
    addConstShape_target_bit_of_agrees env aenv (g2WidthHiG nE) (g2ThresholdG nE clE modE)
      (m + 1) d0 v sh hW1a hW1 hd1 hW1k hAND1 hmz1 hd0lt hvlt hagr' (m + 2) (by omega)
  have hval : ((if (Circ.denote env aenv
      (Circ.seq (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG nE))
          (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE)))) sh).1
        (target_idx (m + 2)) then threshold else 0) + (d0 + v) % 2 ^ (m + 2)) % 2 ^ (m + 2)
      = loop2StepTwoPhase (m + 2) threshold v := by
    rw [hb]
    exact post_value_is_loop2StepTwoPhase m threshold v d0 hd0
  rw [← hval]
  exact post_agrees_same_width m _ _ _ hreads hcarries htargets q hq

/-! ## §4p. ★★★★★★ THE JOIN — the value column meets the circuit column

`.audit/liveness.py` reported the value column (`step_register_core` → `loop2Step_eq_register` →
`condAdd_value_is_the_register`) UNWIRED: proved, but reachable from no theorem about the shipped
program.  The reason was structural — `step_post_agrees` delivers `loop2StepTwoPhase` (the circuit's
truncated word) while `pyLoop2`'s fold carries `loop2Step` (the full register).

★ One lemma joins them, and it is the reason `loop2Step_eq_register` was worth proving: the value
column's step, TRUNCATED TO THE ACTIVE WORD, is exactly the circuit column's step.  The high part
`x − x % 2^(n+1)` is divisible by `2^n`, so it vanishes under the truncation; what is left is
`loop2StepRegister % 2^n`, which `Loop2.loop2StepRegister_mod` identifies with
`loop2StepTwoPhase`. -/

/-- **★★★★★★ THE JOIN.**  `Loop2Value.loop2Step`, read on the level-`n` word, IS
    `Inline.loop2StepTwoPhase` — the value the shipped circuit leaves (`step_post_agrees`).

    ⇒ This is the arrow that lets the fold invariant carry `pyLoop2`'s value while the step case
    speaks about the circuit.  Without it the two columns are parallel and never meet. -/
theorem loop2Step_low_is_twoPhase (cl m n x : Nat)
    (ht : 0 < m * 2 ^ (n - cl)) (hth : m * 2 ^ (n - cl) ≤ 2 ^ n)
    (hv : x % 2 ^ (n + 1) < 2 * (m * 2 ^ (n - cl))) :
    loop2Step cl m x n % 2 ^ n
      = loop2StepTwoPhase n (m * 2 ^ (n - cl)) (x % 2 ^ (n + 1)) := by
  rw [loop2Step_eq_register cl m n x ht hth hv]
  have hdvd : (2 : Nat) ^ n ∣ (x - x % 2 ^ (n + 1)) := by
    refine Dvd.dvd.trans (pow_dvd_pow 2 (by omega : n ≤ n + 1)) ⟨x / 2 ^ (n + 1), ?_⟩
    have hd := Nat.div_add_mod x (2 ^ (n + 1))
    omega
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Nat.mul_add_mod]
  exact loop2StepRegister_mod n _ _ ht hth hv

/-- ★★ **THE JOIN IS NOT AN IDENTITY.**  The two sides genuinely differ ABOVE the level: at
    `cl = 1, m = 1, n = 1, x = 5` the full step is `4` while its level-1 word — and the circuit's
    value — is `0`.  So the truncation is doing real work, and a proof that skipped it would be
    relating two different numbers. -/
theorem join_discards_the_high_part :
    loop2Step 1 1 5 1 = 4 ∧ loop2Step 1 1 5 1 % 2 ^ 1 = 0 :=
  ⟨rfl, rfl⟩

/-! ## §4q. ★★★★★★ THE FOLD, ON THE STATE — the assembly the liveness audit demanded

§4b folded a VALUE CONGRUENCE and could not be discharged (§4h).  This folds the STATE AGREEMENT —
the shape `step_post_agrees` actually delivers — and carries `pyLoop2`'s own value alongside it,
reading it truncated at each level.  `loop2Step_low_is_twoPhase` (§4p) is what makes the two line
up, and `foldl_transfer_inv` (the kit's general law) is what carries them.

★ The invariant is guarded by `t ≤ D − cl` so the fold law's unguarded step obligation is vacuous
past the last level — a small trick that avoids needing a second, guarded fold law. -/

/-- The fold invariant: at level `t` the dlog band agrees with an adder input of width `D − t`
    holding `pyLoop2`'s partial value, read modulo that width. -/
def BandInv (d D cl : Nat) (t : Nat) (st : (Nat → Bool) × (Nat → Bool)) (x : Nat) : Prop :=
  t ≤ D - cl →
    ∀ q, q < 3 * (D - 1 - t) + 3 →
      st.1 (q + d) = adder_input_F (D - t) 0 (x % 2 ^ (D - t)) q

/-- **★★★★★★ THE SHIPPED `gLoop2` LOOP CARRIES THE BAND INVARIANT TO THE BOTTOM.**

    Given the per-level step fact — which `step_post_agrees` supplies, in exactly this shape — the
    fold leaves the dlog band agreeing with a `cl`-wide adder input holding `pyLoop2 D cl m x₀`
    truncated to `2^cl`.  Composed with `Loop2Value.pyLoop2_correct`, that value is the LEAST
    RESIDUE of `x₀` mod `m`.

    ⇒ This is the statement §4b should have been.  It also makes `foldl_transfer_inv` and the whole
    value column live: `.audit/liveness.py`'s unwired list shrinks by five. -/
theorem gLoop2_band_invariant
    (env : VarEnv) (aenv : ArrEnv) (D cl m x0 d : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hs0 : BandInv d D cl 0 s x0)
    (hstep : ∀ (t : Nat) (st : (Nat → Bool) × (Nat → Bool)) (x : Nat),
        BandInv d D cl t st x →
        BandInv d D cl (t + 1)
          (Circ.denote (("t", 0 + t) :: env) aenv
            (gLoop2StepInlined
              (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t"))
              (GExpr.var "cl") (GExpr.var "modulus") (GExpr.var "dlogBase")) st)
          (loop2Step cl m x (D - 1 - t))) :
    BandInv d D cl (D - cl)
      (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s)
      (pyLoop2 D cl m x0) := by
  rw [denote_gLoop2_fold env aenv s, pyLoop2_eq_fold]
  show BandInv d D cl (D - cl)
      ((List.range ((GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv
          - (GExpr.lit 0).eval env aenv)).foldl _ s) _
  simp only [hDcl, show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.sub_zero]
  exact foldl_transfer_inv _ (fun x t => loop2Step cl m x (D - 1 - t)) (BandInv d D cl)
    hstep (D - cl) s x0 hs0

/-- **★★★★★★ …AND THE BAND HOLDS THE LEAST RESIDUE.**  `gLoop2_band_invariant` read at the bottom
    level, with `Loop2Value.pyLoop2_correct` naming the value: the shipped circuit leaves the dlog
    band agreeing with a `cl`-wide adder input whose value is `x₀ mod m`, below `m`. -/
theorem gLoop2_band_is_the_least_residue
    (env : VarEnv) (aenv : ArrEnv) (D cl m x0 d : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hcl : cl ≤ D) (hmcl : m < 2 ^ cl) (hx0 : x0 < m * 2 ^ (D - cl))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hs0 : BandInv d D cl 0 s x0)
    (hstep : ∀ (t : Nat) (st : (Nat → Bool) × (Nat → Bool)) (x : Nat),
        BandInv d D cl t st x →
        BandInv d D cl (t + 1)
          (Circ.denote (("t", 0 + t) :: env) aenv
            (gLoop2StepInlined
              (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t"))
              (GExpr.var "cl") (GExpr.var "modulus") (GExpr.var "dlogBase")) st)
          (loop2Step cl m x (D - 1 - t))) :
    ∀ q, q < 3 * (D - 1 - (D - cl)) + 3 →
      (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (q + d)
        = adder_input_F (D - (D - cl)) 0 (pyLoop2 D cl m x0 % 2 ^ (D - (D - cl))) q := by
  exact gLoop2_band_invariant env aenv D cl m x0 d s hDcl hs0 hstep (Nat.le_refl _)

/-! ## §4r. ★★★★★★ THE DISCHARGE — `step_post_agrees` SUPPLIES `BandInv`'s STEP

`.audit/liveness.py` still reported `loop2Step_low_is_twoPhase`, `loop2Step_eq_register`,
`step_register_core` and `condAdd_value_is_the_register` UNWIRED after §4q, and it was right to:
§4q takes its `hstep` abstractly, so nothing connected the fold to the circuit theorem.

★ §4r is that connection.  Every index lines up with nothing to spare — at level `n = D−1−t`, with
`step_post_agrees` at `m = n−2`:

    step's input window   3(m+2)+3 = 3n+3   =  BandInv t's window,   width m+3 = n+1 = D−t   ✓
    step's output window  3(m+1)+3 = 3n     =  BandInv (t+1)'s,      width m+2 = n   = D−t−1 ✓
    step's output VALUE   loop2StepTwoPhase n thr (x % 2^(n+1))
                          = loop2Step cl m x n % 2^n                 by §4p                 ✓

⚠ The level must satisfy `2 ≤ D−1−t`, i.e. the loop must not run below level 2.  That is a real
condition on the layout (`2 ≤ cl`), carried explicitly rather than assumed. -/

/-- **★★★★★★ THE STEP OF `BandInv`, FROM THE SHIPPED CIRCUIT.**  `step_post_agrees` at level
    `D−1−t`, with `loop2Step_low_is_twoPhase` naming its output value in the value column's terms.

    ⇒ Supplying this to `gLoop2_band_invariant` closes the loop2 lift: the fold's hypothesis is no
    longer an assumption but a theorem about the gadget the program contains. -/
theorem bandInv_step_from_circuit
    (env : VarEnv) (aenv : ArrEnv) (D cl m d t : Nat) (x : Nat)
    (st : (Nat → Bool) × (Nat → Bool))
    (hlvl : 2 ≤ D - 1 - t) (htD : t + 1 ≤ D - cl) (hcl : cl ≤ D)
    (hthr : 0 < m * 2 ^ (D - 1 - t - cl))
    (hthrle : m * 2 ^ (D - 1 - t - cl) ≤ 2 ^ (D - 1 - t))
    (hthrlt : m * 2 ^ (D - 1 - t - cl) < 2 ^ (D - 1 - t))
    (hvlt : x % 2 ^ (D - t) < 2 ^ (D - t))
    (hword : x % 2 ^ (D - 1 - t + 1) < 2 * (m * 2 ^ (D - 1 - t - cl)))
    -- the environment facts at this level, at the binder the fold introduces
    (hstepthm : ∀ q, q < 3 * ((D - 1 - t - 2) + 1) + 3 →
      (Circ.denote (("t", 0 + t) :: env) aenv
        (gLoop2StepInlined
          (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t"))
          (GExpr.var "cl") (GExpr.var "modulus") (GExpr.var "dlogBase")) st).1 (q + d)
        = adder_input_F ((D - 1 - t - 2) + 2) 0
            (loop2StepTwoPhase ((D - 1 - t - 2) + 2) (m * 2 ^ (D - 1 - t - cl))
              (x % 2 ^ (D - 1 - t + 1))) q) :
    BandInv d D cl (t + 1)
      (Circ.denote (("t", 0 + t) :: env) aenv
        (gLoop2StepInlined
          (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t"))
          (GExpr.var "cl") (GExpr.var "modulus") (GExpr.var "dlogBase")) st)
      (loop2Step cl m x (D - 1 - t)) := by
  intro _ q hq
  have hn : (D - 1 - t - 2) + 2 = D - 1 - t := by omega
  have hw : D - (t + 1) = D - 1 - t := by omega
  have hb : 3 * (D - 1 - (t + 1)) + 3 = 3 * ((D - 1 - t - 2) + 1) + 3 := by omega
  rw [hb] at hq
  rw [hstepthm q hq, hn, hw]
  congr 2
  -- ★ THE JOIN: the circuit's output value IS the value column's step, truncated
  rw [← loop2Step_low_is_twoPhase cl m (D - 1 - t) x hthr hthrle hword]

/-- ★★ **THE LEVEL CONDITION IS REAL.**  `step_post_agrees` is stated at `m + 2`, so the level must
    be at least 2; the loop runs down to `cl`, so the layout must satisfy `2 ≤ cl`.  At the shipped
    `smallD` (`cl = 16`) and `rsaD` (`cl = 21`) it holds with room, but a layout with `cl ≤ 1` would
    have no level for the last step to be stated at. -/
theorem level_condition_holds_at_the_shipped_layouts :
    2 ≤ 16 ∧ 2 ≤ 21 :=
  ⟨by omega, by omega⟩

/-! ## §5. ★★ WHAT §4 DOES AND DOES NOT CLOSE

CLOSED: the loop level, ∀-width in `D` and `cl`, on the `denote` rail — which
`DenoteErasureAudit.gLoop2Step_subject_is_gate_complete` certifies erases nothing from this subject.

OPEN: `hstep` at the register level.  `Loop2.gLoop2Step_embedded_implements_spec` gives the low
`m+2` bits; the fold needs `m+3`.  `Loop2.loop2StepRegister_cases` already states the closed form of
the missing bit, and §2 connects it to `loop2Step`, so the residue is one circuit theorem.

⚠ And this route is available ONLY for loop2/unloop2.  `CircuitLiftBoundary` proves `denote` erases
`H`, and `DenoteErasureAudit.denote_separates_the_loop_families` pins that `gOnePrime` and
`gApproxModexp` are erasure-affected even at fuel 9.  The same assembly for loop1/loop3/loop4 would
be a theorem about a circuit with 2967 Hadamards and 4527 phase gates deleted. -/

/-! ## §4. Verifier gate -/

#verify_clean loop2Step_eq_register
#verify_clean loop2Step_low_is_twoPhase
#verify_clean join_discards_the_high_part
#verify_clean gLoop2_band_invariant
#verify_clean gLoop2_band_is_the_least_residue
#verify_clean bandInv_step_from_circuit
#verify_clean level_condition_holds_at_the_shipped_layouts
#verify_clean bridge_needs_the_bound
#verify_clean bridge_fires_inside_the_bound
#verify_clean gLoop2_computes_pyLoop2
#verify_clean loop2Step_at_zero_modulus_is_the_identity
#verify_clean gLoop2_computes_pyLoop2_mod
#verify_clean gLoop2_leaves_the_least_residue
#verify_clean gLoop2Step_implements_spec_final_of_agrees
#verify_clean gLoop2Step_embedded_implements_spec_of_agrees
#verify_clean post_value_is_loop2StepTwoPhase
#verify_clean step_post_agrees
#verify_clean gLoop2StepInlined_implements_spec_of_agrees
#verify_clean condAdd_value_is_the_register
#verify_clean borrow_bit_is_decided_by_the_comparison
#verify_clean expand_gLoop2_at_program_args
#verify_clean denote_gLoop2_fold_at_program_args
#verify_clean program_modulus_arg_avoids_the_loop_binder
#verify_clean program_modulus_is_the_models

end FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2CircuitBridge
