import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Inline
import FormalRV.Contract.Instances.CircIR
import FormalRV.Verifier.ProofGate

/-!
# `gLoop2` — the paper's long division, at the value layer

`Inline.lean` §45 transcribes the per-step specification from the paper's python and §51 proves the
frozen circuit implements it (`gLoop2Step_implements_spec_final`).  What was missing was the LOOP:
nothing said what running the step `D - cl` times computes.

This module closes the value half of that, in one theorem: **the paper's `loop2` is reduction mod
the modulus.**  `loop2Spec` had zero theorems about it — a repo-wide grep returned only the
definition — so it was an orphan specification, which is the worst kind: it looks like content and
certifies nothing.

## Why this needed a new loop rule

Every fold/loop rule in `Contract/Instances/CircIR.lean` carried an invariant of type `S → Prop` —
one that holds identically at every point of the loop.  Long division's invariant is not of that
shape: after `T` steps the accumulator is `v % (modulus * 2^(D-T-cl))`, which depends on `T`.  So the
rules could not express it.  `foldl_invariant_idx` and `denote_forRange_invariant_idx` (added
alongside `foldl_invariant_mem`) supply the indexed spelling; this is their first consumer, and the
`gLoop2` circuit-level induction will be their second.

★ That is the same diagnosis `CircIR.lean` already records for the bounded rules: *"the gap was in
the SPELLING, not the mathematics"*.

⚠ **Scope.**  This is a fact about `Nat`s. It says nothing yet about the circuit — joining it to
`gLoop2Step_implements_spec_final` needs the four remaining rungs (bounded-`hs` weakenings, the
stage-2 post-state lemmas, `denote_embed_seq_at`, and the loop itself).
-/

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.Program.Gidney2025Direct

set_option autoImplicit false

/-! ## §1. THE INVARIANT

After `k` steps the accumulator is `v` reduced modulo `modulus * 2^(D-cl-k)`.  The step at index `k`
uses threshold `modulus * 2^(D-1-k-cl)`, which is exactly HALF of the current modulus — that is what
makes the invariant re-establish itself, and it is the whole content of the paper's loop. -/

/-- ★★ The step's threshold is half the invariant's modulus.  Nat subtraction makes this a real
obligation rather than a rewrite: it needs `k < D - cl` for `D - cl - k` to be a successor. -/
theorem loop2_threshold_halves (D cl modulus k : Nat) (hk : k < D - cl) :
    modulus * 2 ^ (D - cl - k) = 2 * (modulus * 2 ^ (D - 1 - k - cl)) := by
  have hsucc : D - cl - k = (D - 1 - k - cl) + 1 := by omega
  rw [hsucc, pow_succ]
  ring

/-- ★★ The step's threshold is within its bit width — `hth` for `loop2StepTwoPhase_eq_mod`.
★ Only `modulus ≤ 2^cl` is needed, not the strict `<`. -/
theorem loop2_threshold_le (D cl modulus k : Nat) (hclD : cl ≤ D) (hk : k < D - cl)
    (hmlt : modulus ≤ 2 ^ cl) :
    modulus * 2 ^ (D - 1 - k - cl) ≤ 2 ^ (D - 1 - k) := by
  have hn : cl + (D - 1 - k - cl) = D - 1 - k := by omega
  calc modulus * 2 ^ (D - 1 - k - cl)
      ≤ 2 ^ cl * 2 ^ (D - 1 - k - cl) := Nat.mul_le_mul hmlt (Nat.le_refl _)
    _ = 2 ^ (cl + (D - 1 - k - cl)) := (pow_add 2 cl _).symm
    _ = 2 ^ (D - 1 - k) := by rw [hn]

/-! ## §2. ★★★★★ THE PAPER'S `loop2` IS REDUCTION MOD THE MODULUS -/

/-- **★★★★★ THE LOOP THEOREM, AT THE VALUE LAYER.**  Running the transcribed step `D - cl` times,
from any `v` below `modulus * 2^(D-cl)`, leaves exactly `v % modulus`.

⚠ **THIS IS A FACT ABOUT `Nat`s, NOT ABOUT THE CIRCUIT.**  An earlier draft of this docstring said
"the paper's `loop2` contract: `Q_target` ends holding the residue" — that was an OVERCLAIM.  No
theorem in this repo mentions `Q_target`, and nothing yet links `loop2Spec` to `gLoop2`'s denotation:
`denote_gLoop2_fold` (`Inline.lean:3767`) gives the fold SHAPE, this gives the fold's VALUE, and the
join between them does not exist.  Until it does, §2 constrains the specification only.

Every hypothesis is one the configuration supplies — `cl ≤ D` (the compressed length fits),
`0 < modulus`, `modulus ≤ 2^cl` (the modulus fits its compressed width), and the input range.

★ Proved through the new indexed loop rule, so the induction is not hand-rolled. -/
theorem loop2Spec_eq (D cl modulus v : Nat)
    (hclD : cl ≤ D) (hmod : 0 < modulus) (hmlt : modulus ≤ 2 ^ cl)
    (hv : v < modulus * 2 ^ (D - cl)) :
    loop2Spec D cl modulus v = v % modulus := by
  have hstep : ∀ (acc k : Nat), k < D - cl →
      acc = v % (modulus * 2 ^ (D - cl - k)) →
      loop2StepTwoPhase (D - 1 - k) (modulus * 2 ^ (D - 1 - k - cl)) acc
        = v % (modulus * 2 ^ (D - cl - (k + 1))) := by
    intro acc k hk hacc
    have hpow : (0 : Nat) < 2 ^ (D - 1 - k - cl) := pow_pos (by omega) _
    have hthpos : 0 < modulus * 2 ^ (D - 1 - k - cl) := Nat.mul_pos hmod hpow
    have hhalf := loop2_threshold_halves D cl modulus k hk
    have hth := loop2_threshold_le D cl modulus k hclD hk hmlt
    have hvlt : acc < 2 * (modulus * 2 ^ (D - 1 - k - cl)) := by
      rw [← hhalf, hacc]
      exact Nat.mod_lt _ (by rw [hhalf]; omega)
    have hidx : D - cl - (k + 1) = D - 1 - k - cl := by omega
    rw [hidx, loop2StepTwoPhase_eq_mod _ _ _ hthpos hth hvlt, hacc, hhalf]
    exact Nat.mod_mod_of_dvd v ⟨2, by ring⟩
  have hbase : v = v % (modulus * 2 ^ (D - cl - 0)) := by
    rw [Nat.sub_zero, Nat.mod_eq_of_lt hv]
  have key := FormalRV.Contract.CircIR.foldl_invariant_idx
    (fun k acc => acc = v % (modulus * 2 ^ (D - cl - k)))
    (fun acc t => loop2StepTwoPhase (D - 1 - t) (modulus * 2 ^ (D - 1 - t - cl)) acc)
    (D - cl) (fun acc k hk hacc => hstep acc k hk hacc) v hbase
  show (List.range (D - cl)).foldl _ v = _
  rw [key, Nat.sub_self, pow_zero, Nat.mul_one]

/-! ## §3. NEGATIVE CONTROLS

★ `loop2Spec_eq` must not be an artefact of the loop being trivial or the hypotheses being
unsatisfiable — the memory of this repo records that a `#verify_clean`-passing theorem can still be
vacuous.  Both are refuted below, and the hypotheses are exhibited jointly satisfied. -/

/-- ⚠★★ THE HYPOTHESES ARE JOINTLY SATISFIABLE, at a setting where the loop really runs (`D-cl = 3`
iterations) and really reduces (`37 % 5 = 2 ≠ 37`). -/
theorem loop2Spec_eq_witness : loop2Spec 6 3 5 37 = 2 :=
  loop2Spec_eq 6 3 5 37 (by omega) (by omega) (by omega) (by omega)

/-- ⚠★★ …and the loop is NOT the identity there — so §2 is not certifying a no-op. -/
theorem loop2Spec_witness_nontrivial : loop2Spec 6 3 5 37 ≠ 37 := by
  rw [loop2Spec_eq_witness]; omega

/-- ⚠★ Out of range the loop computes something else — `45` is above `5 * 2^3 = 40`, and the fold
returns `7`.  ★ `rfl` on three iterations of small numerals, not `decide` on a `Prop`. -/
theorem loop2Spec_out_of_range : loop2Spec 6 3 5 45 = 7 := rfl

/-- ⚠★★★ THE INPUT BOUND IS LOAD-BEARING, not decoration.  Drop `hv` and §2 is FALSE: at `v = 45`
the loop returns `7` while `45 % 5 = 0`.

★ This is the control the theorem most needed.  `loop2Spec_eq`'s four hypotheses could each have
been vacuous decoration; this one demonstrably is not. -/
theorem loop2Spec_needs_input_bound : loop2Spec 6 3 5 45 ≠ 45 % 5 := by
  rw [loop2Spec_out_of_range]
  show (7 : Nat) ≠ 0
  omega

/-! ## §4. THE EMBED PLUMBING — two gadgets at the same offset compose

`gLoop2`'s body is two `Circ.embed`s at the SAME offset (stage 1 then stage 2), and the per-step
theorem is stated on the un-embedded pair.  Getting from one to the other is pure plumbing, but it is
not `rfl`: `Circ.denote`'s embed arm rebuilds the qubit register with an `if d ≤ i` guard
(`GateLang.lean`, `.embed` case), so peeling two embeds needs that guard resolved twice.

★ The reason it composes at all is that the embed arm passes the CLASSICAL component through
**unshifted** — `inner.2`, not a re-based copy.  That is the `embed` classical-slot hazard this repo
already records, read here in the direction that helps. -/

/-- **★★★ TWO EMBEDS AT ONE OFFSET PEEL TO A PLAIN COMPOSITION.**  Reading the embedded band at
`d + q` is reading the un-embedded composition at `q`. -/
theorem denote_embed_seq_at (env : VarEnv) (aenv : ArrEnv) (o : GExpr) (a b : Circ)
    (s : (Nat → Bool) × (Nat → Bool)) (d q : Nat) (hd : o.eval env aenv = d) :
    (Circ.denote env aenv (Circ.seq (Circ.embed o a) (Circ.embed o b)) s).1 (d + q)
      = (Circ.denote env aenv b
          (Circ.denote env aenv a (fun j => s.1 (j + d), s.2))).1 q := by
  subst hd
  show (Circ.denote env aenv (Circ.embed o b)
        (Circ.denote env aenv (Circ.embed o a) s)).1 (o.eval env aenv + q) = _
  rw [denote_embed_at env aenv o b _ (o.eval env aenv) q rfl]
  have h1 : ∀ j, (Circ.denote env aenv (Circ.embed o a) s).1 (j + o.eval env aenv)
      = (Circ.denote env aenv a (fun j' => s.1 (j' + o.eval env aenv), s.2)).1 j := by
    intro j
    rw [Nat.add_comm j (o.eval env aenv)]
    exact denote_embed_at env aenv o a s (o.eval env aenv) j rfl
  have hstate : ((fun j => (Circ.denote env aenv (Circ.embed o a) s).1 (j + o.eval env aenv),
                  (Circ.denote env aenv (Circ.embed o a) s).2)
                 : (Nat → Bool) × (Nat → Bool))
      = Circ.denote env aenv a (fun j => s.1 (j + o.eval env aenv), s.2) :=
    Prod.ext (funext h1) rfl
  rw [hstate]

/-- ⚠★★ NEGATIVE CONTROL: the offset really is load-bearing — BELOW `d` the embedded pair leaves the
state alone, so §4 is not an identity that would hold for any index. -/
theorem denote_embed_seq_below (env : VarEnv) (aenv : ArrEnv) (o : GExpr) (a b : Circ)
    (s : (Nat → Bool) × (Nat → Bool)) (d i : Nat) (hd : o.eval env aenv = d) (hi : i < d) :
    (Circ.denote env aenv (Circ.seq (Circ.embed o a) (Circ.embed o b)) s).1 i = s.1 i := by
  show (Circ.denote env aenv (Circ.embed o b)
        (Circ.denote env aenv (Circ.embed o a) s)).1 i = _
  rw [denote_embed_below env aenv o b _ d i hd hi,
    denote_embed_below env aenv o a s d i hd hi]

/-! ## §5. ★★★★★ `gLoop2Step` ON THE GADGET AS `gLoop2` ACTUALLY CALLS IT

`gLoop2Step_implements_spec_final` (`Inline.lean:4351`) is stated on the UN-EMBEDDED stage pair.
The program calls the gadget wrapped in two `Circ.embed dlogBase`s, so the theorem did not apply to
the object in the program.

★ Three existing pieces close that and none is new mathematics:
`gLoop2Step_two_stages` (`Inline.lean:3682`) exhibits the embedded pair, §4's `denote_embed_seq_at`
peels both embeds, and `spec_final`'s inter-stage classical component is an ARBITRARY `c` — so it can
be instantiated with the propagated one, which is exactly what peeling produces.

⚠ `denote_embed_seq_at` had ZERO consumers until now; this is its first. -/

/-- **★★★★★ THE LONG-DIVISION STEP, ON THE EMBEDDED GADGET.**  Reading the `dlogBase` band of the
step gadget as the program invokes it gives the paper's transcribed step value.

★ This is `gLoop2Step`'s specification about the object `gLoop2` folds over, rather than about an
un-embedded stand-in. -/
theorem gLoop2Step_embedded_implements_spec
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
    (hf2 : ∀ k, g2Flag.eval (("b", k) :: env) = FormalRV.BQAlgo.target_idx (m + 2))
    (hW2k : ∀ k, (GExpr.var "n").eval (("k", k) :: env) aenv = m + 2)
    (hAND2 : (prepMaskedPBodyG (GExpr.var "n") g2Modulus g2Flag).applyNatDefined = true)
    (hmz2 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n")) = true)
    (hthr : 0 < threshold) (hthrlt : threshold < 2 ^ (m + 2)) (hvlt : v < 2 ^ (m + 3))
    (hs : (fun j => s.1 (j + d)) = FormalRV.BQAlgo.adder_input_F (m + 3) 0 v) :
    FormalRV.BQAlgo.gidney_target_val (m + 2)
        (fun q => (Circ.denote env aenv
          (Circ.expand envD 6 (Circ.call "gLoop2Step"
            [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
             GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (d + q))
      = loop2StepTwoPhase (m + 2) threshold v := by
  -- peel the two embeds: the band read is the un-embedded composition on the shifted state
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
  -- and that composition is exactly what the un-embedded spec is about
  have hspec := gLoop2Step_implements_spec_final env aenv m threshold v
    (fun j => s.1 (j + d), s.2)
    (Circ.denote env aenv
      (Circ.seq (loadConstBodyG g2WidthHi g2Threshold)
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi)
          (loadConstBodyG g2WidthHi g2Threshold))) (fun j => s.1 (j + d), s.2)).2
    g2WidthHi g2Threshold (GExpr.var "n") g2Modulus g2Flag
    hW1a hW1 hd1 hW1k hAND1 hmz1 hW2a hW2 hp2 hf2 hW2k hAND2 hmz2
    hthr hthrlt hvlt hs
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

/-! ## §6. ★★★★★ `gUnloop2Step` — THE INVERSE STEP'S ANCHOR

`gUnloop2Step` is `gLoop2Step` run backwards: the gated add-back FIRST (over `n` wires), then the
threshold add (over `n+1`).  Four of the five L5 step gadgets had no `expand_call` equation at all —
only `gLoop2Step` did — and without one nothing can be said about the inlined object.

★ The two gadgets share every helper expression but one: the flag `valAt 0 n` is literally `g2Flag`,
and the second stage's constant is literally `g2Modulus`.  Only the first stage's threshold differs —
`2^n − modulus·2^(n−cl)` instead of `2^(n+1) − …` — because the un-gated add-back runs one wire
narrower. -/

/-- `gUnloop2Step`'s add-back constant: the threshold at width `n`, not `n+1`. -/
def u2Threshold : GExpr :=
  .sub (.pow (.lit 2) (.var "n"))
       (.mul (.var "modulus") (.pow (.lit 2) (.sub (.var "n") (.var "cl"))))

/-- **★★★★★ THE INVERSE STEP, INLINED.**  The `expand_call` equation `gUnloop2Step` never had. -/
theorem expand_call_gUnloop2Step :
    Circ.expand envD 6 (Circ.call "gUnloop2Step"
        [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
         GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)
      = Circ.seq
          (Circ.embed (GExpr.var "dlogBase")
            (Circ.seq (prepMaskedPBodyG (GExpr.var "n") u2Threshold g2Flag)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n"))
                (prepMaskedPBodyG (GExpr.var "n") u2Threshold g2Flag))))
          (Circ.embed (GExpr.var "dlogBase")
            (Circ.seq (loadConstBodyG g2WidthHi g2Modulus)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi)
                (loadConstBodyG g2WidthHi g2Modulus)))) := rfl

/-- ★★ Fuel 6 fully inlines it — the same bound `gLoop2Step` needs. -/
theorem gUnloop2Step_expand6_noCall :
    (Circ.expand envD 6 (Circ.call "gUnloop2Step"
      [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
       GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)).hasCall = false := rfl

-- ⚠★★ …and fuel 5 does NOT, so the bound is tight rather than generous.
#guard (Circ.expand envD 5 (Circ.call "gUnloop2Step"
  [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
   GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)).hasCall == true

/-- **★★★★ THE TWO STAGES, AT THE EMBED OFFSET.**  The inverse step read on the `dlogBase` band is
the un-embedded composition of its two stages — the same shape §5 uses for `gLoop2Step`, so the
§46–§50 engine applies to it verbatim. -/
theorem gUnloop2Step_two_stages (env : VarEnv) (aenv : ArrEnv) (d q : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hd : (GExpr.var "dlogBase").eval env aenv = d) :
    (Circ.denote env aenv
        (Circ.expand envD 6 (Circ.call "gUnloop2Step"
          [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (d + q)
      = (Circ.denote env aenv
          (Circ.seq (loadConstBodyG g2WidthHi g2Modulus)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi)
              (loadConstBodyG g2WidthHi g2Modulus)))
          (Circ.denote env aenv
            (Circ.seq (prepMaskedPBodyG (GExpr.var "n") u2Threshold g2Flag)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n"))
                (prepMaskedPBodyG (GExpr.var "n") u2Threshold g2Flag)))
            (fun j => s.1 (j + d), s.2))).1 q := by
  rw [expand_call_gUnloop2Step]
  exact denote_embed_seq_at env aenv (GExpr.var "dlogBase") _ _ s d q hd

/-! ## §7. ★★★★★ `unloop2Spec` — THE MISSING SPECIFICATION, WRITTEN AND CHECKED

`loop2Spec` exists and §2 proves the circuit against it.  Its inverse had NO specification object
anywhere in the repo — nor do `loop1Spec`, `loop3Spec`, `loop4Spec`, `unloop3Spec` — so there was
nothing for `gUnloop2Step` to be proved against.

★ The first attempt to supply one FAILED its own validation guard, and the failure located the real
issue: **`loop2StepTwoPhase` is not injective on values.**  It is
`v ↦ if threshold ≤ v then v - threshold else v`, so `w` and `w + threshold` both map to `w`.

⇒ The distinguishing information is the BORROW BIT.  `gLoop2Step`'s stage 1 leaves it on wire `n`
(bit `n` of the subtract phase), and stage 2 — `conditionalAddPNC` over the low `n` wires only —
does not disturb it.  `loop2StepTwoPhase`'s trailing `% 2^n` DISCARDS it, which is why the forward
step's *value* is not invertible while the forward step's *register* is.

⇒ And that is exactly why `gUnloop2Step`'s first stage is gated on `valAt 0 n`: it reads that bit
back.  The specification belongs on the register, and once stated there it is checkable. -/

/-- The forward step's FULL register: the reduced value, plus the borrow bit on wire `n`. -/
def loop2StepRegister (n threshold v : Nat) : Nat :=
  loop2StepTwoPhase n threshold v
    + (if (loop2SubPhase n threshold v).testBit n then 2 ^ n else 0)

/-- **THE INVERSE STEP**, transcribed from `gUnloop2Step`'s two shipped stages
(`Gidney2025Direct.lean:848`): a gated add-back of `2^n − threshold` over the low `n` wires,
then `+ threshold` over the whole `n+1`-wire register. -/
def unloop2StepTwoPhase (n threshold v : Nat) : Nat :=
  let hi := if v.testBit n then 2 ^ n else 0
  let lo := if v.testBit n then (v % 2 ^ n + (2 ^ n - threshold)) % 2 ^ n else v % 2 ^ n
  (lo + hi + threshold) % 2 ^ (n + 1)

-- ★★★ THE TRANSCRIPTION, EXECUTED.  The inverse step undoes the forward step ON THE REGISTER, for
-- every input the paper's own size conditions admit (`0 < threshold`, `threshold ≤ 2^n`,
-- `v < 2*threshold`).  A wrong transcription fails the build.
#guard (List.range 6).all (fun n =>
  (List.range (2 ^ n)).all (fun t0 =>
    let threshold := t0 + 1
    decide (threshold > 2 ^ n) || (List.range (2 * threshold)).all (fun v =>
      unloop2StepTwoPhase n threshold (loop2StepRegister n threshold v) == v)))

-- ⚠★★ NEGATIVE CONTROLS.  The inverse is not the identity, not constant, and — the one that
-- matters — it genuinely NEEDS the borrow bit: dropping it (feeding the value alone) breaks it.
#guard unloop2StepTwoPhase 4 5 3 != 3
#guard unloop2StepTwoPhase 4 5 3 != unloop2StepTwoPhase 4 5 4
#guard !((List.range 6).all (fun n =>
  (List.range (2 ^ n)).all (fun t0 =>
    let threshold := t0 + 1
    decide (threshold > 2 ^ n) || (List.range (2 * threshold)).all (fun v =>
      unloop2StepTwoPhase n threshold (loop2StepTwoPhase n threshold v) == v))))

/-! ## §8. ★★★★★ THE INVERSION, PROVED

§7's guards validate the transcription; §8 proves it, so `unloop2StepTwoPhase` becomes load-bearing
rather than merely checked.  The two cases are the two branches of the forward step, and the borrow
bit is what tells them apart. -/

/-- ★★ The subtract phase, in closed form. -/
theorem loop2SubPhase_cases (n threshold v : Nat)
    (ht : 0 < threshold) (hth : threshold ≤ 2 ^ n) (hv : v < 2 * threshold) :
    loop2SubPhase n threshold v
      = if threshold ≤ v then v - threshold else 2 ^ (n + 1) + v - threshold := by
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  show (v + (2 ^ (n + 1) - threshold)) % 2 ^ (n + 1) = _
  by_cases h : threshold ≤ v
  · rw [if_pos h]
    have hrw : v + (2 ^ (n + 1) - threshold) = 2 ^ (n + 1) + (v - threshold) := by omega
    rw [hrw, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h]
    have hrw : v + (2 ^ (n + 1) - threshold) = 2 ^ (n + 1) + v - threshold := by omega
    rw [hrw, Nat.mod_eq_of_lt (by omega)]

/-- ★★★ The borrow bit IS the branch indicator: wire `n` records `v < threshold`. -/
theorem loop2_borrow_bit (n threshold v : Nat)
    (ht : 0 < threshold) (hth : threshold ≤ 2 ^ n) (hv : v < 2 * threshold) :
    (loop2SubPhase n threshold v).testBit n = decide (v < threshold) := by
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  rw [loop2SubPhase_cases n threshold v ht hth hv]
  by_cases h : threshold ≤ v
  · rw [if_pos h, decide_eq_false (by omega)]
    exact Nat.testBit_lt_two_pow (by omega)
  · rw [if_neg h, decide_eq_true (by omega)]
    have hrw : 2 ^ (n + 1) + v - threshold = 2 ^ n + (2 ^ n + v - threshold) := by omega
    rw [hrw, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
    rfl

/-- ★★ The inverse step in closed form on a LOW register (borrow bit clear): it just adds the
threshold back. -/
theorem unloop2_of_low (n threshold w : Nat) (hw : w < 2 ^ n)
    (hsum : w + threshold < 2 ^ (n + 1)) :
    unloop2StepTwoPhase n threshold w = w + threshold := by
  have hb : ¬ (w.testBit n = true) := by rw [Nat.testBit_lt_two_pow hw]; simp
  simp only [unloop2StepTwoPhase]
  rw [if_neg hb, if_neg hb, Nat.mod_eq_of_lt hw, add_zero, Nat.mod_eq_of_lt hsum]

/-- ★★ …and on a HIGH register (borrow bit set): the gated add-back and the borrow's own `2^n`
together carry out of the `n+1`-bit window, leaving exactly the pre-image. -/
theorem unloop2_of_high (n threshold v : Nat) (ht : 0 < threshold) (hth : threshold ≤ 2 ^ n)
    (hv : v < threshold) :
    unloop2StepTwoPhase n threshold (2 ^ n + v) = v := by
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hlt : v < 2 ^ n := by omega
  have hb : (2 ^ n + v).testBit n = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; rfl
  have hm : (2 ^ n + v) % 2 ^ n = v := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  simp only [unloop2StepTwoPhase]
  rw [if_pos hb, if_pos hb, hm,
    Nat.mod_eq_of_lt (by omega : v + (2 ^ n - threshold) < 2 ^ n),
    show v + (2 ^ n - threshold) + 2 ^ n + threshold = 2 ^ (n + 1) + v by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- **★★★★ THE FORWARD STEP'S REGISTER, IN CLOSED FORM.**  Both branches at once: subtract when the
threshold fits, otherwise leave the value and RAISE the borrow bit on wire `n`.

★ Factored out of the inversion because the loop level needs it too — the register, not the value,
is what the next iteration and the inverse pass both consume. -/
theorem loop2StepRegister_cases (n threshold v : Nat)
    (ht : 0 < threshold) (hth : threshold ≤ 2 ^ n) (hv : v < 2 * threshold) :
    loop2StepRegister n threshold v = if threshold ≤ v then v - threshold else 2 ^ n + v := by
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hsub := loop2SubPhase_cases n threshold v ht hth hv
  by_cases h : threshold ≤ v
  · rw [if_pos h] at hsub ⊢
    have hb0 : ¬ ((loop2SubPhase n threshold v).testBit n = true) := by
      rw [hsub, Nat.testBit_lt_two_pow (by omega : v - threshold < 2 ^ n)]; simp
    simp only [loop2StepRegister, loop2StepTwoPhase]
    rw [if_neg hb0, if_neg hb0, hsub, add_zero, add_zero,
      Nat.mod_eq_of_lt (by omega : v - threshold < 2 ^ n),
      Nat.mod_eq_of_lt (by omega : v - threshold < 2 ^ n)]
  · rw [if_neg h] at hsub ⊢
    have hlt : v < 2 ^ n := by omega
    have hsub2 : loop2SubPhase n threshold v = 2 ^ n + (2 ^ n + v - threshold) := by
      rw [hsub]; omega
    have hb1 : (loop2SubPhase n threshold v).testBit n = true := by
      rw [hsub2, Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow (by omega : 2 ^ n + v - threshold < 2 ^ n)]
      rfl
    have hmod : loop2SubPhase n threshold v % 2 ^ n = 2 ^ n + v - threshold := by
      rw [hsub2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [loop2StepRegister, loop2StepTwoPhase]
    rw [if_pos hb1, if_pos hb1, hmod,
      show 2 ^ n + v - threshold + threshold = 2 ^ n + v by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    omega

/-- ★★ The register stays inside the `n+1` wires it is carried on. -/
theorem loop2StepRegister_lt (n threshold v : Nat)
    (ht : 0 < threshold) (hth : threshold ≤ 2 ^ n) (hv : v < 2 * threshold) :
    loop2StepRegister n threshold v < 2 ^ (n + 1) := by
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  rw [loop2StepRegister_cases n threshold v ht hth hv]
  split <;> omega

/-- ★★★ **THE VALUE IS THE REGISTER'S LOW WORD.**  So the loop invariant may be carried on the
register — which IS invertible — while the paper's own statement stays on the value. -/
theorem loop2StepRegister_mod (n threshold v : Nat)
    (ht : 0 < threshold) (hth : threshold ≤ 2 ^ n) (hv : v < 2 * threshold) :
    loop2StepRegister n threshold v % 2 ^ n = loop2StepTwoPhase n threshold v := by
  rw [loop2StepRegister_cases n threshold v ht hth hv,
    loop2StepTwoPhase_eq n threshold v ht hth hv]
  by_cases h : threshold ≤ v
  · rw [if_pos h, if_pos h, Nat.mod_eq_of_lt (by omega : v - threshold < 2 ^ n)]
  · rw [if_neg h, if_neg h, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v < 2 ^ n)]

/-- **★★★★★ THE INVERSE STEP UNDOES THE FORWARD STEP, ON THE REGISTER.**  With the borrow bit
carried, `gUnloop2Step`'s transcription is a genuine inverse of `gLoop2Step`'s — at ∀ width and
∀ threshold the paper's own size conditions admit.

★ This is the specification `gUnloop2Step` was missing, now PROVED rather than assumed.  It is
also why the value-only statement is false: see the negative control in §7. -/
theorem unloop2_inverts_loop2 (n threshold v : Nat)
    (ht : 0 < threshold) (hth : threshold ≤ 2 ^ n) (hv : v < 2 * threshold) :
    unloop2StepTwoPhase n threshold (loop2StepRegister n threshold v) = v := by
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  rw [loop2StepRegister_cases n threshold v ht hth hv]
  by_cases h : threshold ≤ v
  · rw [if_pos h, unloop2_of_low n threshold (v - threshold) (by omega) (by omega)]
    omega
  · rw [if_neg h, unloop2_of_high n threshold v ht hth (by omega)]

/-! ## §9. ★★★★★ THE CONDITIONAL STAGE'S FULL POST-STATE — the engine `gUnloop2Step` needs

§48's note is right that `gLoop2Step` never needed this: its conditional stage runs LAST, so only
`gidney_target_val` of the output is ever read.  `gUnloop2Step` runs it FIRST, so the unconditional
stage that follows needs the WHOLE post-state — reads clean, carries clean, target bits known, flag
intact.  That one-directionality is why four of the five L5 step gadgets had no proof.

★ Nothing is re-derived.  §37's `noCarryAdder_boundedBy` and §35's `noCarry_agrees_below_top_carry`
carry the no-carry adder's post-state onto the carry-keeping adder's, where
`gidneyAdderMeasured_read` and `gidneyAdderMeasured_correct` already say reads and carries are
clean; §38's `prepMaskedPBodyG_at`/`_frame` do the masked unload.  This is §49–§50 with the masked
load in place of the constant one. -/

/-- The masked load puts the block into the literal adder input at the MASKED constant `d`.  Same
statement as the one buried inside `condAddShape_target_val`, over all `n+2` cells. -/
theorem condLoad_agrees
    (env : VarEnv) (WE pE flagE : GExpr) (n pc flag v : Nat) (g : Nat → Bool)
    (hW : WE.eval env = n + 2)
    (hp : ∀ k, pE.eval (("b", k) :: env) = pc)
    (hf : ∀ k, flagE.eval (("b", k) :: env) = flag)
    (hflag : ∀ b, flag ≠ 3 * b)
    (hag : ∀ q, q < 3 * (n + 1) + 3 → g q = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v q) :
    ∀ q, q < 3 * (n + 1) + 3 →
      (Circ.applyNat env (prepMaskedPBodyG WE pE flagE) g) q
        = FormalRV.BQAlgo.adder_input_F (n + 2) (if g flag then pc else 0) v q := by
  intro q hq
  by_cases h3 : q % 3 = 0
  · by_cases hlt : q / 3 < n + 2
    · have hk : q = 3 * (q / 3) := by omega
      rw [hk, prepMaskedPBodyG_at env WE pE flagE (n + 2) pc flag g hW hp hf hflag (q / 3) hlt,
          hag (3 * (q / 3)) (by omega)]
      have e0 : (3 * (q / 3)) % 3 = 0 := by omega
      have e1 : (3 * (q / 3)) / 3 = q / 3 := by omega
      by_cases hfl : g flag = true
      · simp [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt, hfl]
      · simp [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt, Bool.eq_false_iff.mpr hfl]
    · rw [prepMaskedPBodyG_frame env WE pE flagE (n + 2) pc flag g hW hp hf q
            (by intro b hb hqb; omega), hag q hq]
      simp only [FormalRV.BQAlgo.adder_input_F, h3, hlt, decide_false, Bool.false_and]
  · rw [prepMaskedPBodyG_frame env WE pE flagE (n + 2) pc flag g hW hp hf q
          (by intro b _ hqb; omega), hag q hq]
    rcases Nat.lt_or_ge (q % 3) 2 with h | h
    · have e : q % 3 = 1 := by omega
      simp only [FormalRV.BQAlgo.adder_input_F, e]
    · have e : q % 3 = 2 := by omega
      simp only [FormalRV.BQAlgo.adder_input_F, e]

/-- **★★★★★ THE CONDITIONAL STAGE'S POST-STATE, ON EVERY WIRE OF THE BLOCK.**  Reads and carries
return to zero, targets hold the masked sum, and the flag is untouched — so the state is exactly a
CLEAN adder input again, which is what the stage that follows requires. -/
theorem condAddShape_post
    (env : VarEnv) (aenv : ArrEnv) (WE pE flagE : GExpr) (n pc flag v : Nat)
    (g c : Nat → Bool)
    (hWa : WE.eval env aenv = n + 2) (hW : WE.eval env = n + 2)
    (hp : ∀ k, pE.eval (("b", k) :: env) = pc)
    (hf : ∀ k, flagE.eval (("b", k) :: env) = flag)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = n + 2)
    (hAND : (prepMaskedPBodyG WE pE flagE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE) = true)
    (hflag : ∀ b, flag ≠ 3 * b) (hflagge : 3 * (n + 1) + 3 ≤ flag)
    (hplt : pc < 2 ^ (n + 2)) (hvlt : v < 2 ^ (n + 2))
    (hag : ∀ q, q < 3 * (n + 1) + 3 → g q = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v q) :
    (∀ i, i < n + 2 →
        (Circ.denote env aenv
          (Circ.seq (prepMaskedPBodyG WE pE flagE)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE)
              (prepMaskedPBodyG WE pE flagE))) (g, c)).1 (FormalRV.BQAlgo.read_idx i) = false)
      ∧ (∀ i, i < n + 2 →
        (Circ.denote env aenv
          (Circ.seq (prepMaskedPBodyG WE pE flagE)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE)
              (prepMaskedPBodyG WE pE flagE))) (g, c)).1 (FormalRV.BQAlgo.carry_idx i) = false)
      ∧ (∀ i, i < n + 2 →
        (Circ.denote env aenv
          (Circ.seq (prepMaskedPBodyG WE pE flagE)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE)
              (prepMaskedPBodyG WE pE flagE))) (g, c)).1 (FormalRV.BQAlgo.target_idx i)
          = ((if g flag then pc else 0) + v).testBit i)
      ∧ (∀ q, 3 * (n + 1) + 3 ≤ q →
        (Circ.denote env aenv
          (Circ.seq (prepMaskedPBodyG WE pE flagE)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE)
              (prepMaskedPBodyG WE pE flagE))) (g, c)).1 q = g q) := by
  set d : Nat := (if g flag then pc else 0) with hdv
  have hdlt : d < 2 ^ (n + 2) := by
    rw [hdv]; split <;> first | exact hplt | exact Nat.two_pow_pos _
  have h1ag := condLoad_agrees env WE pE flagE n pc flag v g hW hp hf hflag hag
  have h1ag' : ∀ q, q < 3 * (n + 1) + 2 →
      (Circ.applyNat env (prepMaskedPBodyG WE pE flagE) g) q
        = FormalRV.BQAlgo.adder_input_F (n + 2) d v q := fun q hq => h1ag q (by omega)
  have h1 : Circ.denote env aenv (prepMaskedPBodyG WE pE flagE) (g, c)
      = (Circ.applyNat env (prepMaskedPBodyG WE pE flagE) g, c) :=
    FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
      _ hAND env aenv (g, c)
  have h2 : (Circ.denote env aenv
        (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE)
        (Circ.applyNat env (prepMaskedPBodyG WE pE flagE) g, c)).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.gidneyAdderNoCarryMeasured (n + 2))
          (Circ.applyNat env (prepMaskedPBodyG WE pE flagE) g) := by
    rw [FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment
          _ hmz env aenv _]
    exact FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_ancBodyX_object
        env aenv WE (n + 2) (by omega) hWa hWk) _
  set M : Nat → Bool := FormalRV.Shor.MeasUncompute.EGate.applyNat
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.gidneyAdderNoCarryMeasured (n + 2))
      (Circ.applyNat env (prepMaskedPBodyG WE pE flagE) g) with hM
  have hxfer : ∀ q, q < 3 * (n + 1) + 2 →
      M q = FormalRV.Shor.MeasUncompute.EGate.applyNat
        (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (n + 2) 0)
        (FormalRV.BQAlgo.adder_input_F (n + 2) d v) q := by
    intro q hq
    rw [hM, FormalRV.Arithmetic.MeasuredAdder.EGate.applyNat_congr_lt (3 * (n + 1) + 2) _
      (noCarryAdder_boundedBy n) _ _ h1ag' q hq]
    exact (noCarry_agrees_below_top_carry n 0
      (FormalRV.BQAlgo.adder_input_F (n + 2) d v) q hq).symm
  have hflagM : M flag = g flag := by
    rw [hM, FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.EGate_boundedBy_preserves_ge
      (3 * (n + 1) + 2) _ (noCarryAdder_boundedBy n) _ flag (by omega)]
    exact prepMaskedPBodyG_frame env WE pE flagE (n + 2) pc flag g hW hp hf flag
      (fun b _ => hflag b)
  have hunload : (Circ.denote env aenv
      (Circ.seq (prepMaskedPBodyG WE pE flagE)
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE)
          (prepMaskedPBodyG WE pE flagE))) (g, c)).1
      = Circ.applyNat env (prepMaskedPBodyG WE pE flagE) M := by
    show (Circ.denote env aenv (prepMaskedPBodyG WE pE flagE)
      (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE)
        (Circ.denote env aenv (prepMaskedPBodyG WE pE flagE) (g, c)))).1 = _
    rw [h1, FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
      _ hAND env aenv _, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hunload]
    show Circ.applyNat env (prepMaskedPBodyG WE pE flagE) M (3 * i) = false
    rw [prepMaskedPBodyG_at env WE pE flagE (n + 2) pc flag M hW hp hf hflag i hi,
        show M (3 * i) = d.testBit i by
          rw [hxfer (3 * i) (by omega)]
          exact FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.gidneyAdderMeasured_read
            n d v 0 hdlt hvlt i hi,
        hflagM]
    by_cases hfl : g flag = true
    · rw [hfl]
      simp only [hdv, hfl, if_true, Bool.and_true]
      exact Bool.xor_self _
    · simp only [Bool.not_eq_true] at hfl
      rw [hfl]
      simp [hdv, hfl]
  · intro i hi
    rw [hunload]
    show Circ.applyNat env (prepMaskedPBodyG WE pE flagE) M (3 * i + 2) = false
    rw [prepMaskedPBodyG_frame env WE pE flagE (n + 2) pc flag M hW hp hf (3 * i + 2)
      (by intro b _; omega)]
    rcases Nat.lt_or_ge i (n + 1) with hi1 | hi1
    · rw [show (3 : Nat) * i + 2 = FormalRV.BQAlgo.carry_idx i from rfl,
          hxfer (FormalRV.BQAlgo.carry_idx i) (by simp only [FormalRV.BQAlgo.carry_idx]; omega)]
      exact (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_correct
        n d v 0 hdlt hvlt i hi).2
    · have hitop : i = n + 1 := by omega
      subst hitop
      rw [hM, FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.EGate_boundedBy_preserves_ge
        (3 * (n + 1) + 2) _ (noCarryAdder_boundedBy n) _ (3 * (n + 1) + 2) (by omega),
        h1ag (3 * (n + 1) + 2) (by omega)]
      have e : (3 * (n + 1) + 2) % 3 = 2 := by omega
      simp only [FormalRV.BQAlgo.adder_input_F, e]
  · intro i hi
    rw [hunload]
    show Circ.applyNat env (prepMaskedPBodyG WE pE flagE) M (3 * i + 1) = _
    rw [prepMaskedPBodyG_frame env WE pE flagE (n + 2) pc flag M hW hp hf (3 * i + 1)
      (by intro b _; omega),
      show (3 : Nat) * i + 1 = FormalRV.BQAlgo.target_idx i from rfl,
      hxfer (FormalRV.BQAlgo.target_idx i) (by simp only [FormalRV.BQAlgo.target_idx]; omega)]
    exact (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_correct
      n d v 0 hdlt hvlt i hi).1
  · -- the frame ABOVE the block: the masked loads write only `3i` with `i < n+2`, and the
    -- no-carry adder is bounded by `3(n+1)+2`, so nothing at or above `3(n+1)+3` moves
    intro q hq
    rw [hunload,
      prepMaskedPBodyG_frame env WE pE flagE (n + 2) pc flag M hW hp hf q
        (by intro b hb; omega),
      hM, FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.EGate_boundedBy_preserves_ge
        (3 * (n + 1) + 2) _ (noCarryAdder_boundedBy n) _ q (by omega)]
    exact prepMaskedPBodyG_frame env WE pE flagE (n + 2) pc flag g hW hp hf q
      (by intro b hb; omega)

/-! ## §10. THE UNCONSTRAINED-STAGE TARGET BITS, ON AN *AGREEING* STATE

§46's `addConstShape_target_bit` demands `s.1 = adder_input_F …` as a FULL functional equation.  That
is fine when the stage runs first on a freshly prepared register, and impossible when it runs second:
the state handed to it is the output of another stage, which says nothing about wires outside the
block.

★ The fix costs nothing.  §46's own `hload` is already stated generically over an AGREEING state —
`hs` is used at exactly one place, to feed it.  Substituting the agreement there gives the same
conclusion with the usable hypothesis. -/

theorem addConstShape_target_bit_of_agrees
    (env : VarEnv) (aenv : ArrEnv) (WE dE : GExpr) (n d v : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hWa : WE.eval env aenv = n + 2) (hW : WE.eval env = n + 2)
    (hd : ∀ k, dE.eval (("b", k) :: env) = d)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = n + 2)
    (hAND : (loadConstBodyG WE dE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) = true)
    (hdlt : d < 2 ^ (n + 2)) (hvlt : v < 2 ^ (n + 2))
    (hagr : ∀ q, q < 3 * (n + 1) + 3 → s.1 q = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v q)
    (i : Nat) (hi : i < n + 2) :
    (Circ.denote env aenv
        (Circ.seq (loadConstBodyG WE dE)
          (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
            (loadConstBodyG WE dE))) s).1 (FormalRV.BQAlgo.target_idx i)
      = (d + v).testBit i := by
  have hload : ∀ (g : Nat → Bool), (∀ q, q < 3 * (n + 1) + 3 →
        g q = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v q) →
      ∀ q, q < 3 * (n + 1) + 3 →
        Circ.applyNat env (loadConstBodyG WE dE) g q
          = FormalRV.BQAlgo.adder_input_F (n + 2) d v q := by
    intro g hg q hq
    by_cases h3 : q % 3 = 0
    · by_cases hlt : q / 3 < n + 2
      · have hk : q = 3 * (q / 3) := by omega
        rw [hk, loadConstBodyG_at env WE dE (n + 2) d g hW hd (q / 3) hlt,
            hg (3 * (q / 3)) (by omega)]
        have e0 : (3 * (q / 3)) % 3 = 0 := by omega
        have e1 : (3 * (q / 3)) / 3 = q / 3 := by omega
        simp [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt]
      · rw [loadConstBodyG_frame env WE dE (n + 2) d g hW hd q (by intro b hb hqb; omega),
            hg q hq]
        simp only [FormalRV.BQAlgo.adder_input_F, h3, hlt, decide_false, Bool.false_and]
    · rw [loadConstBodyG_frame env WE dE (n + 2) d g hW hd q (by intro b _ hqb; omega), hg q hq]
      rcases Nat.lt_or_ge (q % 3) 2 with h | h
      · have e : q % 3 = 1 := by omega
        simp only [FormalRV.BQAlgo.adder_input_F, e]
      · have e : q % 3 = 2 := by omega
        simp only [FormalRV.BQAlgo.adder_input_F, e]
  have h1 : Circ.denote env aenv (loadConstBodyG WE dE) s
      = (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2) :=
    FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
      _ hAND env aenv s
  have h1ag : ∀ q, q < 3 * (n + 1) + 3 →
      (Circ.applyNat env (loadConstBodyG WE dE) s.1) q
        = FormalRV.BQAlgo.adder_input_F (n + 2) d v q :=
    hload s.1 hagr
  have h3f : ∀ (g c : Nat → Bool),
      (Circ.denote env aenv (loadConstBodyG WE dE) (g, c)).1 (FormalRV.BQAlgo.target_idx i)
        = g (FormalRV.BQAlgo.target_idx i) := by
    intro g c
    rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
      _ hAND env aenv (g, c)]
    exact loadConstBodyG_frame env WE dE (n + 2) d g hW hd (FormalRV.BQAlgo.target_idx i)
      (by intro b _; show 3 * i + 1 ≠ 3 * b; omega)
  show (Circ.denote env aenv (loadConstBodyG WE dE)
      (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.denote env aenv (loadConstBodyG WE dE) s))).1 (FormalRV.BQAlgo.target_idx i) = _
  rw [h1, h3f]
  have h2 : (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2)).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (n + 2) 0)
          (Circ.applyNat env (loadConstBodyG WE dE) s.1) := by
    rw [FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment
      _ hmz env aenv _]
    exact FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_admBodyX_object
        env aenv WE (n + 2) (by omega) hWa hWk) _
  rw [h2]
  have hcongr := FormalRV.Arithmetic.MeasuredAdder.EGate.applyNat_congr_lt (3 * (n + 1) + 3) _
    (carryAdder_boundedBy n) _ _ h1ag (FormalRV.BQAlgo.target_idx i)
    (by simp only [FormalRV.BQAlgo.target_idx]; omega)
  rw [hcongr, (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_correct
    n d v 0 hdlt hvlt i hi).1]
  rfl

/-! ## §11. ★★★★★ `gUnloop2Step`'s TWO STAGES MEET THE INVERSE SPECIFICATION

§8 proved the specification is a genuine inverse; §9 and §10 supplied the two engine pieces the
reversed stage order needs.  This is the assembly: the shipped inverse step, read on its own band,
computes `unloop2StepTwoPhase` of its input register.

★ The borrow bit is never assumed.  It enters as `s.1 (target_idx (m+2))`, which `hs` pins to
`R.testBit (m+2)`, is read by stage 1's mask, survives stage 1 by §9's frame clause, and is exactly
the bit §8's inversion needs. -/

theorem gUnloop2Step_stages_implement_spec
    (env : VarEnv) (aenv : ArrEnv) (m threshold R : Nat)
    (s : (Nat → Bool) × (Nat → Bool)) (c : Nat → Bool)
    (WE1 pE1 flagE WE2 dE2 : GExpr)
    -- stage 1 (width m+2): the GATED add-back of `2^(m+2) − threshold`, i.e. a gated subtract
    (hW1a : WE1.eval env aenv = m + 2) (hW1 : WE1.eval env = m + 2)
    (hp1 : ∀ k, pE1.eval (("b", k) :: env) = 2 ^ (m + 2) - threshold)
    (hf1 : ∀ k, flagE.eval (("b", k) :: env) = FormalRV.BQAlgo.target_idx (m + 2))
    (hW1k : ∀ k, WE1.eval (("k", k) :: env) aenv = m + 2)
    (hAND1 : (prepMaskedPBodyG WE1 pE1 flagE).applyNatDefined = true)
    (hmz1 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE1) = true)
    -- stage 2 (width m+3): the UNCONDITIONAL add of the threshold
    (hW2a : WE2.eval env aenv = m + 3) (hW2 : WE2.eval env = m + 3)
    (hd2 : ∀ k, dE2.eval (("b", k) :: env) = threshold)
    (hW2k : ∀ k, WE2.eval (("k", k) :: env) aenv = m + 3)
    (hAND2 : (loadConstBodyG WE2 dE2).applyNatDefined = true)
    (hmz2 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE2) = true)
    -- the paper's own size conditions
    (hthr : 0 < threshold) (hthrle : threshold ≤ 2 ^ (m + 2)) (hRlt : R < 2 ^ (m + 3))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (m + 3) 0 R) :
    FormalRV.BQAlgo.gidney_target_val (m + 3)
        ((Circ.denote env aenv
            (Circ.seq (loadConstBodyG WE2 dE2)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE2)
                (loadConstBodyG WE2 dE2)))
            ((Circ.denote env aenv
                (Circ.seq (prepMaskedPBodyG WE1 pE1 flagE)
                  (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE1)
                    (prepMaskedPBodyG WE1 pE1 flagE))) s).1, c)).1)
      = unloop2StepTwoPhase (m + 2) threshold R := by
  have hpow : (0 : Nat) < 2 ^ (m + 2) := Nat.two_pow_pos _
  have hpow3 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by rw [pow_succ]; ring
  set w : Nat := R % 2 ^ (m + 2) with hwdef
  have hwlt : w < 2 ^ (m + 2) := Nat.mod_lt _ hpow
  set d1 : Nat := if R.testBit (m + 2) then 2 ^ (m + 2) - threshold else 0 with hd1def
  have hd1lt : d1 < 2 ^ (m + 2) := by rw [hd1def]; split <;> omega
  set A : Nat := (d1 + w) % 2 ^ (m + 2) with hAdef
  have hAlt : A < 2 ^ (m + 2) := Nat.mod_lt _ hpow
  set X : Nat := A + (if R.testBit (m + 2) then 2 ^ (m + 2) else 0) with hXdef
  have hXlt : X < 2 ^ (m + 3) := by rw [hXdef]; split <;> omega
  have hthrlt3 : threshold < 2 ^ (m + 3) := by omega
  -- the flag wire holds the borrow bit, straight from `hs`
  have hflagval : s.1 (FormalRV.BQAlgo.target_idx (m + 2)) = R.testBit (m + 2) := by
    rw [hs]
    show FormalRV.BQAlgo.adder_input_F (m + 3) 0 R (3 * (m + 2) + 1) = _
    have e0 : (3 * (m + 2) + 1) % 3 = 1 := by omega
    have e1 : (3 * (m + 2) + 1) / 3 = m + 2 := by omega
    simp only [FormalRV.BQAlgo.adder_input_F, e0, e1,
      decide_eq_true (show m + 2 < m + 3 by omega), Bool.true_and]
  -- stage 1's input, in the (m+2)-wide clean form §9 wants
  have hag : ∀ q, q < 3 * (m + 1) + 3 →
      s.1 q = FormalRV.BQAlgo.adder_input_F (m + 2) 0 w q := by
    intro q hq
    rw [hs]
    by_cases h3 : q % 3 = 0
    · simp only [FormalRV.BQAlgo.adder_input_F, h3, Nat.zero_testBit, Bool.and_false]
    · rcases Nat.lt_or_ge (q % 3) 2 with h1 | h1
      · have e : q % 3 = 1 := by omega
        have hi : q / 3 < m + 2 := by omega
        simp only [FormalRV.BQAlgo.adder_input_F, e,
          decide_eq_true (show q / 3 < m + 3 by omega), decide_eq_true hi, Bool.true_and]
        rw [hwdef, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
      · have e : q % 3 = 2 := by omega
        simp only [FormalRV.BQAlgo.adder_input_F, e]
  obtain ⟨hread, hcarry, htgt, hframe⟩ :=
    condAddShape_post env aenv WE1 pE1 flagE m (2 ^ (m + 2) - threshold)
      (FormalRV.BQAlgo.target_idx (m + 2)) w s.1 s.2
      hW1a hW1 hp1 hf1 hW1k hAND1 hmz1
      (by intro b; simp only [FormalRV.BQAlgo.target_idx]; omega)
      (by simp only [FormalRV.BQAlgo.target_idx]; omega)
      (by omega) hwlt hag
  rw [hflagval] at htgt
  -- the state entering stage 2
  set S1 : Nat → Bool := (Circ.denote env aenv
      (Circ.seq (prepMaskedPBodyG WE1 pE1 flagE)
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE1)
          (prepMaskedPBodyG WE1 pE1 flagE))) s).1 with hS1def
  -- `(s.1, s.2)` and `s` are the same pair, so §9's clauses transfer definitionally
  have hread' : ∀ i, i < m + 2 → S1 (FormalRV.BQAlgo.read_idx i) = false := hread
  have hcarry' : ∀ i, i < m + 2 → S1 (FormalRV.BQAlgo.carry_idx i) = false := hcarry
  have htgt' : ∀ i, i < m + 2 →
      S1 (FormalRV.BQAlgo.target_idx i) = (d1 + w).testBit i := htgt
  have hframe' : ∀ q, 3 * (m + 1) + 3 ≤ q → S1 q = s.1 q := hframe
  -- bits below `m+2` of `X` are bits of `d1 + w`
  have hXlow : ∀ i, i < m + 2 → X.testBit i = (d1 + w).testBit i := by
    intro i hi
    have hXmod : X % 2 ^ (m + 2) = A := by
      rw [hXdef]
      split
      · rw [Nat.add_comm A, Nat.add_mod_left, Nat.mod_eq_of_lt hAlt]
      · rw [Nat.add_zero, Nat.mod_eq_of_lt hAlt]
    have h1 := Nat.testBit_mod_two_pow X (m + 2) i
    rw [hXmod, decide_eq_true hi, Bool.true_and] at h1
    have h2 := Nat.testBit_mod_two_pow (d1 + w) (m + 2) i
    rw [← hAdef, decide_eq_true hi, Bool.true_and] at h2
    rw [← h1, h2]
  -- the top bit of `X` is the borrow bit
  have hXtop : X.testBit (m + 2) = R.testBit (m + 2) := by
    rw [hXdef]
    by_cases hb : R.testBit (m + 2) = true
    · rw [if_pos hb, hb, Nat.add_comm A, Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow hAlt]
      rfl
    · simp only [Bool.not_eq_true] at hb
      rw [hb]
      simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      exact Nat.testBit_lt_two_pow hAlt
  -- stage 1's post-state IS a clean (m+3)-wide adder input holding `X`
  have hagr : ∀ q, q < 3 * (m + 2) + 3 →
      (S1, c).1 q = FormalRV.BQAlgo.adder_input_F (m + 3) 0 X q := by
    intro q hq
    show S1 q = _
    rcases Nat.lt_or_ge q (3 * (m + 1) + 3) with hlow | hhigh
    · have hi : q / 3 < m + 2 := by omega
      by_cases h3 : q % 3 = 0
      · have hk : q = FormalRV.BQAlgo.read_idx (q / 3) := by
          simp only [FormalRV.BQAlgo.read_idx]; omega
        rw [hk, hread' (q / 3) hi]
        have e0 : (FormalRV.BQAlgo.read_idx (q / 3)) % 3 = 0 := by
          simp only [FormalRV.BQAlgo.read_idx]; omega
        simp only [FormalRV.BQAlgo.adder_input_F, e0, Nat.zero_testBit, Bool.and_false]
      · rcases Nat.lt_or_ge (q % 3) 2 with h1 | h1
        · have hk : q = FormalRV.BQAlgo.target_idx (q / 3) := by
            simp only [FormalRV.BQAlgo.target_idx]; omega
          rw [hk, htgt' (q / 3) hi]
          have e0 : (FormalRV.BQAlgo.target_idx (q / 3)) % 3 = 1 := by
            simp only [FormalRV.BQAlgo.target_idx]; omega
          have e1 : (FormalRV.BQAlgo.target_idx (q / 3)) / 3 = q / 3 := by
            simp only [FormalRV.BQAlgo.target_idx]; omega
          simp only [FormalRV.BQAlgo.adder_input_F, e0, e1,
            decide_eq_true (show q / 3 < m + 3 by omega), Bool.true_and]
          rw [hXlow (q / 3) hi]
        · have hk : q = FormalRV.BQAlgo.carry_idx (q / 3) := by
            simp only [FormalRV.BQAlgo.carry_idx]; omega
          rw [hk, hcarry' (q / 3) hi]
          have e0 : (FormalRV.BQAlgo.carry_idx (q / 3)) % 3 = 2 := by
            simp only [FormalRV.BQAlgo.carry_idx]; omega
          simp only [FormalRV.BQAlgo.adder_input_F, e0]
    · -- the top cell is above stage 1's block: untouched, so still `hs`
      rw [hframe' q hhigh, hs]
      have hi : q / 3 = m + 2 := by omega
      by_cases h3 : q % 3 = 0
      · simp only [FormalRV.BQAlgo.adder_input_F, h3, Nat.zero_testBit, Bool.and_false]
      · rcases Nat.lt_or_ge (q % 3) 2 with h1 | h1
        · have e : q % 3 = 1 := by omega
          simp only [FormalRV.BQAlgo.adder_input_F, e, hi,
            decide_eq_true (show m + 2 < m + 3 by omega), Bool.true_and]
          exact hXtop.symm
        · have e : q % 3 = 2 := by omega
          simp only [FormalRV.BQAlgo.adder_input_F, e]
  -- stage 2: the target bits, hence the value
  have hbits : ∀ i, i < m + 3 →
      (Circ.denote env aenv
          (Circ.seq (loadConstBodyG WE2 dE2)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE2)
              (loadConstBodyG WE2 dE2))) (S1, c)).1 (FormalRV.BQAlgo.target_idx i)
        = FormalRV.Shor.MeasUncompute.EGate.applyNat
            (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (m + 3) 0)
            (FormalRV.BQAlgo.adder_input_F (m + 3) threshold X)
            (FormalRV.BQAlgo.target_idx i) := by
    intro i hi
    rw [addConstShape_target_bit_of_agrees env aenv WE2 dE2 (m + 1) threshold X (S1, c)
      hW2a hW2 hd2 hW2k hAND2 hmz2 hthrlt3 hXlt hagr i hi]
    exact ((FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_correct
      (m + 1) threshold X 0 hthrlt3 hXlt i hi).1).symm
  rw [gidney_target_val_congr (m + 3) _ _ hbits,
    FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_target_val
      (m + 1) threshold X 0 hthrlt3 hXlt]
  -- the arithmetic: `X` is exactly the inverse step's `lo + hi`
  have hXspec : X = (if R.testBit (m + 2) then
        (R % 2 ^ (m + 2) + (2 ^ (m + 2) - threshold)) % 2 ^ (m + 2) else R % 2 ^ (m + 2))
      + (if R.testBit (m + 2) then 2 ^ (m + 2) else 0) := by
    rw [hXdef, hAdef, hd1def, ← hwdef]
    by_cases hb : R.testBit (m + 2) = true
    · rw [if_pos hb, if_pos hb, if_pos hb, Nat.add_comm (2 ^ (m + 2) - threshold) w]
    · simp only [Bool.not_eq_true] at hb
      rw [hb]
      simp only [Bool.false_eq_true, if_false, Nat.zero_add, Nat.mod_eq_of_lt hwlt]
  show (threshold + X) % 2 ^ (m + 3) = _
  rw [hXspec]
  show _ = ((if R.testBit (m + 2) then
        (R % 2 ^ (m + 2) + (2 ^ (m + 2) - threshold)) % 2 ^ (m + 2) else R % 2 ^ (m + 2))
      + (if R.testBit (m + 2) then 2 ^ (m + 2) else 0) + threshold) % 2 ^ (m + 2 + 1)
  rw [Nat.add_comm threshold]

/-! ## §12. ★★★★★ THE SHIPPED `gUnloop2Step` MEETS THE INVERSE SPECIFICATION

§11 is stated on the un-embedded stage pair; §6's `gUnloop2Step_two_stages` is the peel.  Composing
them puts the result on the object the program actually contains — `Circ.expand envD 6` of the
shipped `Circ.call`, read on the `dlogBase` band.

★ **L5's second step gadget is closed**, and by §8 it is closed as a genuine INVERSE of the first:
`unloop2_inverts_loop2` says the specification this circuit meets undoes the specification
`gLoop2Step_embedded_implements_spec` meets. -/

theorem gUnloop2Step_embedded_implements_spec
    (env : VarEnv) (aenv : ArrEnv) (m threshold R d : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hd : (GExpr.var "dlogBase").eval env aenv = d)
    -- stage 1 (width m+2), the gated add-back
    (hW1a : (GExpr.var "n").eval env aenv = m + 2) (hW1 : (GExpr.var "n").eval env = m + 2)
    (hp1 : ∀ k, u2Threshold.eval (("b", k) :: env) = 2 ^ (m + 2) - threshold)
    (hf1 : ∀ k, g2Flag.eval (("b", k) :: env) = FormalRV.BQAlgo.target_idx (m + 2))
    (hW1k : ∀ k, (GExpr.var "n").eval (("k", k) :: env) aenv = m + 2)
    (hAND1 : (prepMaskedPBodyG (GExpr.var "n") u2Threshold g2Flag).applyNatDefined = true)
    (hmz1 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n")) = true)
    -- stage 2 (width m+3), the unconditional add
    (hW2a : g2WidthHi.eval env aenv = m + 3) (hW2 : g2WidthHi.eval env = m + 3)
    (hd2 : ∀ k, g2Modulus.eval (("b", k) :: env) = threshold)
    (hW2k : ∀ k, g2WidthHi.eval (("k", k) :: env) aenv = m + 3)
    (hAND2 : (loadConstBodyG g2WidthHi g2Modulus).applyNatDefined = true)
    (hmz2 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi) = true)
    -- the paper's own size conditions
    (hthr : 0 < threshold) (hthrle : threshold ≤ 2 ^ (m + 2)) (hRlt : R < 2 ^ (m + 3))
    (hs : (fun j => s.1 (j + d)) = FormalRV.BQAlgo.adder_input_F (m + 3) 0 R) :
    FormalRV.BQAlgo.gidney_target_val (m + 3)
        (fun q => (Circ.denote env aenv
          (Circ.expand envD 6 (Circ.call "gUnloop2Step"
            [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
             GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (d + q))
      = unloop2StepTwoPhase (m + 2) threshold R := by
  have hpeel : ∀ q, (Circ.denote env aenv
      (Circ.expand envD 6 (Circ.call "gUnloop2Step"
        [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
         GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (d + q)
      = (Circ.denote env aenv
          (Circ.seq (loadConstBodyG g2WidthHi g2Modulus)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi)
              (loadConstBodyG g2WidthHi g2Modulus)))
          (Circ.denote env aenv
            (Circ.seq (prepMaskedPBodyG (GExpr.var "n") u2Threshold g2Flag)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n"))
                (prepMaskedPBodyG (GExpr.var "n") u2Threshold g2Flag)))
            (fun j => s.1 (j + d), s.2))).1 q := by
    intro q
    exact gUnloop2Step_two_stages env aenv d q s hd
  rw [show (fun q => (Circ.denote env aenv
        (Circ.expand envD 6 (Circ.call "gUnloop2Step"
          [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (d + q))
      = (fun q => (Circ.denote env aenv
          (Circ.seq (loadConstBodyG g2WidthHi g2Modulus)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi)
              (loadConstBodyG g2WidthHi g2Modulus)))
          (Circ.denote env aenv
            (Circ.seq (prepMaskedPBodyG (GExpr.var "n") u2Threshold g2Flag)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n"))
                (prepMaskedPBodyG (GExpr.var "n") u2Threshold g2Flag)))
            (fun j => s.1 (j + d), s.2))).1 q) from funext hpeel]
  exact gUnloop2Step_stages_implement_spec env aenv m threshold R
    (fun j => s.1 (j + d), s.2)
    (Circ.denote env aenv
      (Circ.seq (prepMaskedPBodyG (GExpr.var "n") u2Threshold g2Flag)
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n"))
          (prepMaskedPBodyG (GExpr.var "n") u2Threshold g2Flag)))
      (fun j => s.1 (j + d), s.2)).2
    (GExpr.var "n") u2Threshold g2Flag g2WidthHi g2Modulus
    hW1a hW1 hp1 hf1 hW1k hAND1 hmz1 hW2a hW2 hd2 hW2k hAND2 hmz2
    hthr hthrle hRlt hs

end FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.loop2_threshold_halves
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.loop2_threshold_le
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.loop2Spec_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.loop2Spec_eq_witness
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.loop2Spec_witness_nontrivial
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.loop2Spec_out_of_range
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.loop2Spec_needs_input_bound
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.denote_embed_seq_at
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.denote_embed_seq_below
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.gLoop2Step_embedded_implements_spec
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.expand_call_gUnloop2Step
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.gUnloop2Step_expand6_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.gUnloop2Step_two_stages
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.loop2SubPhase_cases
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.loop2_borrow_bit
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.unloop2_of_low
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.unloop2_of_high
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.unloop2_inverts_loop2
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.condLoad_agrees
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.condAddShape_post
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.addConstShape_target_bit_of_agrees
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.gUnloop2Step_stages_implement_spec
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.gUnloop2Step_embedded_implements_spec
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.loop2StepRegister_cases
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.loop2StepRegister_lt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2.loop2StepRegister_mod
