/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.LoopLiftKit — **THE LOOP-AGNOSTIC HALF OF A
  CIRCUIT LIFT.**

  Lifting a loop of the frozen program from its `Nat` reference model to the `Circ` AST splits in
  two.  One half is about THAT loop — its step's arithmetic, its value law, its argument list at the
  call site.  The other half is the same every time, and is here:

    * a FOLD LAW carrying an invariant across levels (`foldl_transfer_inv` and its two weaker forms);
    * the BAND DECODER, and how a fixed-width read truncates to a per-level one
      (`gidney_target_val_truncate`, `bandVal_truncates`) — the repo had NO lemma about
      `gidney_target_val` before this;
    * the WINDOW ARITHMETIC of the `read/target/carry` interleaving;
    * the ADDER-INPUT SHAPE, and how one stage's post-state becomes the next stage's hypothesis
      (`post_agrees_same_width`, and `post_agrees_at_next_level` for the narrowing case);
    * the CONSTANT-LOAD STAGE on an AGREEING state (`loadConstBodyG_agrees`) and its three
      `addConstShape_*_of_agrees` consequences.

  ★ Extracted from `Loop2CircuitBridge` after that file reached 46 theorems and a count showed
  **28 of them mentioned no loop2 object at all**.  Keeping them there made the reuse invisible.

  ⚠ **Nothing here is an abstraction of the program.**  The §5 group is about `loadConstBodyG`,
  `admBodyX` and `condAddShape_post` — the SHIPPED gadgets, as `Circ.expand envD` produces them.  A
  lift built on this kit still runs through the actual parametric circuit; the kit only stops each
  loop from re-deriving the same twenty-odd lemmas.

  ## ⚠⚠ THE LIVENESS DISCIPLINE — and what it currently reports

  A proof obligation connects the PROGRAM to the SPEC.  A lemma is justified only if it is
  transitively USED by such an obligation; anything else is true-but-unwired, and worse than
  useless because it can make a column LOOK proved when nothing joins it to the circuit.

  `.audit/liveness.py` checks this mechanically: roots = theorems whose STATEMENT mentions a
  shipped object (`envD`, `loadConstBodyG`, `admBodyX`, `ancBodyX`, `prepMaskedPBodyG`,
  `gLoop2StepInlined`); everything else must be reachable from a root, or be a declared
  NON-VACUITY WITNESS (evidence that a hypothesis is load-bearing — those are for the reader, not
  steps, and are listed in the script).

  ⚠ **IT CURRENTLY REPORTS 14 UNWIRED DECLARATIONS**, and they are not noise — they localise a real
  gap.  Three of them are the VALUE column (`step_register_core` → `loop2Step_eq_register` →
  `condAdd_value_is_the_register`) and one is the fold law (`foldl_transfer_inv`).  They are dead
  because **the circuit column and the value column are both proved and NOT JOINED**:
  `step_post_agrees` delivers a STATE AGREEMENT, while `gLoop2_leaves_the_least_residue` still takes
  its `hstep` as a hypothesis in VALUE-CONGRUENCE form.  Until that join is made, the value chain
  hangs off the circuit chain rather than being connected to it.

  The remaining four groups are honest surplus: the decoder group (`bandVal_truncates`,
  `gidney_target_val_*`) was built for a readout match `step_post_agrees` turned out not to need;
  `post_agrees_at_next_level` is the narrowing transfer that does not compose (see
  `the_two_transfers_differ`); the `next_window_*` lemmas are reproved inline by `omega` inside
  `post_agrees_same_width`; `step_operands_fit` was inlined as `Nat.mod_lt`.

  ⇒ **The acceptance test for the join is that this list shrinks to the witnesses.**  Re-run
  `python3 .audit/liveness.py` — it exits non-zero while anything is unwired.

  ⚠ And the kit proves nothing about any particular loop.  A caller still owes: its own step law,
  the identification of the circuit's post-state VALUE with the model's, the expansion at the
  program's REAL argument list, and the level bookkeeping.  `Loop2CircuitBridge` is the worked
  example; `loadConstBodyG_agrees` is the piece that made three of its five restatements one-liners.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.Core
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.LoopLiftKit

open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo (gidney_target_val target_idx read_idx carry_idx adder_input_F)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
  (loadConstBodyG loadConstBodyG_at loadConstBodyG_frame carryAdder_boundedBy prepMaskedPBodyG)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2
  (addConstShape_target_bit_of_agrees condAddShape_post)

/-- **★★★★★ THE STEP, IN CLOSED FORM.**  The shipped fold body, on a register whose high part is
    `Q·(2q)` and whose active word is `v`, subtracts the threshold when it fits and otherwise
    borrows — which is exactly `loop2StepRegister`'s two cases. -/
theorem step_register_core (P Q thr v q : Nat) (hPQ : P = 2 * Q) (hQ : 0 < Q)
    (hth : thr ≤ Q) (hv : v < 2 * thr) :
    (if (Q * (2 * q) + (v + P - thr % P) % P) / Q % 2 = 1
     then ((Q * (2 * q) + (v + P - thr % P) % P)
             - (Q * (2 * q) + (v + P - thr % P) % P) % Q)
            + ((Q * (2 * q) + (v + P - thr % P) % P) % Q + thr) % Q
     else Q * (2 * q) + (v + P - thr % P) % P)
      = Q * (2 * q) + (if thr ≤ v then v - thr else Q + v) := by
  subst hPQ
  have hthmod : thr % (2 * Q) = thr := Nat.mod_eq_of_lt (by omega)
  rw [hthmod]
  by_cases hc : thr ≤ v
  · -- no borrow: the active word drops below `Q`, so bit `n` stays clear
    have hw : v + 2 * Q - thr = v - thr + 2 * Q := by omega
    have hlt : v - thr < Q := by omega
    rw [hw, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : v - thr < 2 * Q),
      Nat.mul_add_div hQ, Nat.div_eq_of_lt hlt, Nat.add_zero, Nat.mul_mod_right]
    rw [if_neg (by omega : ¬ (0 : Nat) = 1), if_pos hc]
  · -- borrow: the active word lands in `[Q, 2Q)`, bit `n` is set, and the second stage adds it back
    have hvt : v < thr := by omega
    have hlo : Q ≤ v + 2 * Q - thr := by omega
    have hhi : v + 2 * Q - thr < 2 * Q := by omega
    rw [Nat.mod_eq_of_lt hhi]
    have hw1 : (v + 2 * Q - thr) / Q = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hdiv : (Q * (2 * q) + (v + 2 * Q - thr)) / Q = 2 * q + 1 := by
      rw [Nat.mul_add_div hQ, hw1]
    have hmod : (Q * (2 * q) + (v + 2 * Q - thr)) % Q = v + 2 * Q - thr - Q := by
      rw [Nat.mul_add_mod, Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, Nat.mul_add_mod, hmod]
    rw [if_pos (by omega : (1 : Nat) % 2 = 1)]
    have hback : (v + 2 * Q - thr - Q + thr) % Q = v := by
      have he : v + 2 * Q - thr - Q + thr = v + Q := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hback, if_neg hc]
    omega

/-- **★★★★ FOLD TRANSFER.**  If a readout intertwines a state-fold with a value-fold step by step,
    it intertwines them wholesale.

    ★ GENERALISED 2026-08-11 over the readout's CODOMAIN (`β`, was `Nat`).  The prime-loop lift in
    `Audit/Gidney2025/EndToEndSemantics.lean` reads a PAIR `(Q_dlog, Q_result)`, so a `Nat`-valued
    readout could not express it and a near-duplicate would have been added.  Every existing
    consumer instantiates `β := Nat` and is unaffected. -/
theorem foldl_transfer {S β : Type} (F : S → Nat → S) (G : β → Nat → β) (r : S → β) :
    ∀ (k : Nat), (∀ t s, t < k → r (F s t) = G (r s) t) →
      ∀ s, r ((List.range k).foldl F s) = (List.range k).foldl G (r s) := by
  intro k
  induction k with
  | zero => intro _ s; simp
  | succ k ih =>
      intro h s
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [h k _ (by omega), ih (fun t s' ht => h t s' (by omega)) s]

/-- **★★★★★ FOLD TRANSFER, MODULO A SHRINKING WINDOW.**  Each level may lose the top bit, and the
    invariant still reaches the bottom. -/
theorem foldl_transfer_mod {S : Type} (F : S → Nat → S) (G : Nat → Nat → Nat) (r : S → Nat)
    (D cl : Nat)
    (hstep : ∀ (t : Nat) (st : S) (x : Nat), t < D - cl →
        r st ≡ x [MOD 2 ^ (D - t)] → r (F st t) ≡ G x t [MOD 2 ^ (D - t - 1)]) :
    ∀ k, k ≤ D - cl → ∀ (st : S) (x : Nat), r st ≡ x [MOD 2 ^ D] →
      r ((List.range k).foldl F st) ≡ (List.range k).foldl G x [MOD 2 ^ (D - k)] := by
  intro k
  induction k with
  | zero => intro _ st x h; simpa using h
  | succ k ih =>
      intro hk st x h
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hIH := ih (by omega) st x h
      have := hstep k _ _ (by omega) hIH
      have he : D - k - 1 = D - (k + 1) := by omega
      rwa [he] at this

/-- The decoder's output fits its width. -/
theorem gidney_target_val_lt (f : Nat → Bool) : ∀ n, gidney_target_val n f < 2 ^ n := by
  intro n
  induction n with
  | zero => simp [gidney_target_val]
  | succ n ih =>
      simp only [gidney_target_val]
      have h2 : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
      by_cases h : f (target_idx n)
      · rw [if_pos h]; omega
      · rw [if_neg h]; omega

/-- **★★★★★ THE DECODER TRUNCATES.**  Reading `n + k` wires and taking the low `n` bits is reading
    `n` wires — because wire `n + j` contributes `2^(n+j)`, a multiple of `2^n`. -/
theorem gidney_target_val_mod (f : Nat → Bool) (n : Nat) :
    ∀ k, gidney_target_val (n + k) f % 2 ^ n = gidney_target_val n f := by
  intro k
  induction k with
  | zero => exact Nat.mod_eq_of_lt (gidney_target_val_lt f n)
  | succ k ih =>
      have he : n + (k + 1) = n + k + 1 := by omega
      rw [he]
      simp only [gidney_target_val]
      by_cases h : f (target_idx (n + k))
      · rw [if_pos h, show (2 : Nat) ^ (n + k) = 2 ^ n * 2 ^ k by rw [← pow_add],
          Nat.add_mul_mod_self_left]
        exact ih
      · rw [if_neg h, Nat.add_zero]
        exact ih

/-- The same, in the `≤` form the fold uses. -/
theorem gidney_target_val_truncate (f : Nat → Bool) (n W : Nat) (h : n ≤ W) :
    gidney_target_val W f % 2 ^ n = gidney_target_val n f := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  subst hk
  exact gidney_target_val_mod f n k

/-- The band readout at a fixed width `W`, offset `d` — the `r` §4b quantifies over. -/
def bandVal (W d : Nat) (st : (Nat → Bool) × (Nat → Bool)) : Nat :=
  gidney_target_val W (fun q => st.1 (d + q))

/-- **★★★★★★ THE INTERFACE.**  The FIXED full-width readout `bandVal W d`, truncated to level `n`,
    IS the readout `gLoop2Step_embedded_implements_spec` states its conclusion on.

    ⇒ This is the arrow that lets one `r` serve every level of §4b's fold.  With it, discharging
    `hstep` no longer needs a readout that varies with the level — only the step theorem's
    environment hypotheses and its state-shape precondition, both of which are about the circuit
    rather than about the decoder. -/
theorem bandVal_truncates (W n d : Nat) (h : n ≤ W)
    (st : (Nat → Bool) × (Nat → Bool)) :
    bandVal W d st % 2 ^ n = gidney_target_val n (fun q => st.1 (d + q)) :=
  gidney_target_val_truncate _ n W h

/-- ★★ **THE TRUNCATION IS NOT VACUOUS.**  At the all-ones state, width 3 decodes to `7` and width 2
    to `3` — and `7 % 4 = 3`, so `gidney_target_val_truncate` is relating two DIFFERENT numbers. -/
theorem truncation_relates_different_values :
    gidney_target_val 3 (fun _ => true) = 7
  ∧ gidney_target_val 2 (fun _ => true) = 3
  ∧ gidney_target_val 3 (fun _ => true) % 2 ^ 2 = 3 :=
  ⟨rfl, rfl, rfl⟩

/-- **★★★★★ THE QUOTIENT BIT FALLS OUTSIDE THE NEXT LEVEL'S WINDOW.**  Level `n`'s output sets
    `target_idx (n+1) = 3n+4`; level `n−1`'s bounded hypothesis reaches only `q < 3n+3`.

    ⇒ The bit level `n` leaves set is invisible to level `n−1`'s precondition — which is exactly why
    the bounded formulation composes and the full functional equation does not. -/
theorem quotient_bit_outside_next_window (n : Nat) :
    ¬ (target_idx (n + 1) < 3 * n + 3) := by
  show ¬ (3 * (n + 1) + 1 < 3 * n + 3)
  omega

/-- **★★★★★ …AND THE WINDOW HOLDS EXACTLY THE NEXT LEVEL'S TARGETS.**  Within `q < 3n+3` the target
    wires are precisely `target_idx i` for `i < n+1`, so the bounded hypothesis constrains the whole
    of the next register and nothing beyond it. -/
theorem next_window_holds_exactly_the_next_targets (n : Nat) :
    (∀ i, target_idx i < 3 * n + 3 → i < n + 1)
  ∧ (∀ i, i < n + 1 → target_idx i < 3 * n + 3) := by
  constructor <;> intro i hi <;> simp only [target_idx] at * <;> omega

/-- ★★ …and the read/carry wires of the next register are inside it too, so the bounded hypothesis
    really does pin the whole adder-input shape at the next level. -/
theorem next_window_covers_reads_and_carries (n : Nat) :
    (∀ i, i < n + 1 → read_idx i < 3 * n + 3)
  ∧ (∀ i, i < n + 1 → carry_idx i < 3 * n + 3) := by
  constructor <;> intro i hi <;> simp only [read_idx, carry_idx] at * <;> omega

/-- ★★ **THE SEPARATION, CONCRETELY.**  At `n = 5` the next level's window is `q < 18`; the top
    target of that level is `target_idx 5 = 16` (inside) and the quotient bit is `target_idx 6 = 19`
    (outside).  So the window is neither too small nor too large. -/
theorem window_separates_at_five :
    target_idx 5 = 16 ∧ target_idx 6 = 19 ∧ 3 * 5 + 3 = 18 :=
  ⟨rfl, rfl, rfl⟩

/-- **★★★★★ THE LOAD STAGE ON AN AGREEING STATE.**  `loadConstBodyG` maps any state that agrees with
    the adder input BELOW THE BLOCK to the loaded input — the full functional equation is never
    needed, and this is the fact all three `addConstShape_*` lemmas actually run on.

    ★ Extracted from the `hload` block inside `Loop2.addConstShape_target_bit_of_agrees` (`:726-745`),
    where it is a `have` and therefore unreachable. -/
theorem loadConstBodyG_agrees (env : VarEnv) (WE dE : GExpr) (n d v : Nat)
    (hW : WE.eval env = n + 2) (hd : ∀ k, dE.eval (("b", k) :: env) = d) :
    ∀ (g : Nat → Bool), (∀ q, q < 3 * (n + 1) + 3 → g q = adder_input_F (n + 2) 0 v q) →
      ∀ q, q < 3 * (n + 1) + 3 →
        Circ.applyNat env (loadConstBodyG WE dE) g q = adder_input_F (n + 2) d v q := by
  intro g hg q hq
  by_cases h3 : q % 3 = 0
  · by_cases hlt : q / 3 < n + 2
    · have hk : q = 3 * (q / 3) := by omega
      rw [hk, loadConstBodyG_at env WE dE (n + 2) d g hW hd (q / 3) hlt,
          hg (3 * (q / 3)) (by omega)]
      have e0 : (3 * (q / 3)) % 3 = 0 := by omega
      have e1 : (3 * (q / 3)) / 3 = q / 3 := by omega
      simp [adder_input_F, e0, e1, hlt]
    · rw [loadConstBodyG_frame env WE dE (n + 2) d g hW hd q (by intro b hb hqb; omega),
          hg q hq]
      simp only [adder_input_F, h3, hlt, decide_false, Bool.false_and]
  · rw [loadConstBodyG_frame env WE dE (n + 2) d g hW hd q (by intro b _ hqb; omega), hg q hq]
    rcases Nat.lt_or_ge (q % 3) 2 with h | h
    · have e : q % 3 = 1 := by omega
      simp only [adder_input_F, e]
    · have e : q % 3 = 2 := by omega
      simp only [adder_input_F, e]

/-- **★★★★★★ THE READ WIRES ARE CLEARED, ON AN AGREEING STATE.**  `Inline.addConstShape_read_clean`
    with its full functional equation `hs` weakened to agreement below the block — the form the
    previous loop level can actually supply. -/
theorem addConstShape_read_clean_of_agrees
    (env : VarEnv) (aenv : ArrEnv) (WE dE : GExpr) (n d v : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hWa : WE.eval env aenv = n + 2) (hW : WE.eval env = n + 2)
    (hd : ∀ k, dE.eval (("b", k) :: env) = d)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = n + 2)
    (hAND : (loadConstBodyG WE dE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) = true)
    (hdlt : d < 2 ^ (n + 2)) (hvlt : v < 2 ^ (n + 2))
    (hagr : ∀ q, q < 3 * (n + 1) + 3 → s.1 q = adder_input_F (n + 2) 0 v q)
    (i : Nat) (hi : i < n + 2) :
    (Circ.denote env aenv
        (Circ.seq (loadConstBodyG WE dE)
          (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
            (loadConstBodyG WE dE))) s).1 (read_idx i)
      = false := by
  -- ★ THE ONE SUBSTITUTION: §4e's engine in place of the inlined `hload` block
  have hload := loadConstBodyG_agrees env WE dE n d v hW hd s.1 hagr
  have h1 : Circ.denote env aenv (loadConstBodyG WE dE) s
      = (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2) :=
    FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
      _ hAND env aenv s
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
  have hmid : FormalRV.Shor.MeasUncompute.EGate.applyNat
        (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (n + 2) 0)
        (Circ.applyNat env (loadConstBodyG WE dE) s.1) (3 * i) = d.testBit i := by
    have hcongr := FormalRV.Arithmetic.MeasuredAdder.EGate.applyNat_congr_lt (3 * (n + 1) + 3) _
      (carryAdder_boundedBy n) _ _ hload (3 * i) (by omega)
    rw [hcongr]
    exact FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.gidneyAdderMeasured_read
      n d v 0 hdlt hvlt i hi
  show (Circ.denote env aenv (loadConstBodyG WE dE)
      (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.denote env aenv (loadConstBodyG WE dE) s))).1 (3 * i) = false
  rw [h1]
  rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
        _ hAND env aenv _]
  show Circ.applyNat env (loadConstBodyG WE dE)
      (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2)).1 (3 * i) = false
  rw [loadConstBodyG_at env WE dE (n + 2) d _ hW hd i hi, h2, hmid]
  exact Bool.xor_self _

/-- **★★★★★★ THE CARRY WIRES ARE CLEARED, ON AN AGREEING STATE.**  The second missing twin — same
    single substitution as §4f's read version. -/
theorem addConstShape_carry_clean_of_agrees
    (env : VarEnv) (aenv : ArrEnv) (WE dE : GExpr) (n d v : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hWa : WE.eval env aenv = n + 2) (hW : WE.eval env = n + 2)
    (hd : ∀ k, dE.eval (("b", k) :: env) = d)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = n + 2)
    (hAND : (loadConstBodyG WE dE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) = true)
    (hdlt : d < 2 ^ (n + 2)) (hvlt : v < 2 ^ (n + 2))
    (hagr : ∀ q, q < 3 * (n + 1) + 3 → s.1 q = adder_input_F (n + 2) 0 v q)
    (i : Nat) (hi : i < n + 2) :
    (Circ.denote env aenv
        (Circ.seq (loadConstBodyG WE dE)
          (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
            (loadConstBodyG WE dE))) s).1 (carry_idx i)
      = false := by
  have hload := loadConstBodyG_agrees env WE dE n d v hW hd s.1 hagr
  have h1 : Circ.denote env aenv (loadConstBodyG WE dE) s
      = (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2) :=
    FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
      _ hAND env aenv s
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
  have hmid : FormalRV.Shor.MeasUncompute.EGate.applyNat
        (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (n + 2) 0)
        (Circ.applyNat env (loadConstBodyG WE dE) s.1) (carry_idx i) = false := by
    have hcongr := FormalRV.Arithmetic.MeasuredAdder.EGate.applyNat_congr_lt (3 * (n + 1) + 3) _
      (carryAdder_boundedBy n) _ _ hload (carry_idx i)
      (by simp only [FormalRV.BQAlgo.carry_idx]; omega)
    rw [hcongr]
    exact (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_correct n d v 0 hdlt hvlt i hi).2
  show (Circ.denote env aenv (loadConstBodyG WE dE)
      (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.denote env aenv (loadConstBodyG WE dE) s))).1 (carry_idx i) = false
  rw [h1, FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
        _ hAND env aenv _]
  show Circ.applyNat env (loadConstBodyG WE dE)
      (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2)).1 (carry_idx i) = false
  rw [loadConstBodyG_frame env WE dE (n + 2) d _ hW hd (carry_idx i)
        (by intro b _; simp only [FormalRV.BQAlgo.carry_idx]; omega), h2, hmid]

/-- **★★★★★★ `hclean` ON AN AGREEING STATE — the bounded twin of `Inline.addConstShape_clean`.**

    The constant-add stage at width `m+3` leaves a state agreeing with a CLEAN `(m+2)`-wide adder
    input holding the low bits of the subtract phase — now from agreement below the block rather
    than from a full functional equation.

    ★ All three leaves are bounded: `addConstShape_target_bit_of_agrees` already existed in
    `Loop2.lean`; §4f supplied the read and carry twins.  This is the join, and with it the
    remaining chain to `hstep` is two top-level restatements. -/
theorem addConstShape_clean_of_agrees
    (env : VarEnv) (aenv : ArrEnv) (WE dE : GExpr) (m d v : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hWa : WE.eval env aenv = m + 3) (hW : WE.eval env = m + 3)
    (hd : ∀ k, dE.eval (("b", k) :: env) = d)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = m + 3)
    (hAND : (loadConstBodyG WE dE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) = true)
    (hdlt : d < 2 ^ (m + 3)) (hvlt : v < 2 ^ (m + 3))
    (hagr : ∀ q, q < 3 * (m + 2) + 3 → s.1 q = adder_input_F (m + 3) 0 v q) :
    ∀ q, q < 3 * (m + 1) + 2 →
      (Circ.denote env aenv
          (Circ.seq (loadConstBodyG WE dE)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
              (loadConstBodyG WE dE))) s).1 q
        = adder_input_F (m + 2) 0 ((d + v) % 2 ^ (m + 2)) q := by
  intro q hq
  have hW' : WE.eval env aenv = (m + 1) + 2 := hWa
  have hW'' : WE.eval env = (m + 1) + 2 := hW
  have hWk' : ∀ k, WE.eval (("k", k) :: env) aenv = (m + 1) + 2 := hWk
  have hagr' : ∀ q, q < 3 * ((m + 1) + 1) + 3 → s.1 q = adder_input_F ((m + 1) + 2) 0 v q := hagr
  by_cases h3 : q % 3 = 0
  · have hk : q = 3 * (q / 3) := by omega
    have hlt : q / 3 < (m + 1) + 2 := by omega
    rw [hk, show (3 : Nat) * (q / 3) = read_idx (q / 3) from rfl,
        addConstShape_read_clean_of_agrees env aenv WE dE (m + 1) d v s hW' hW'' hd hWk' hAND hmz
          hdlt hvlt hagr' (q / 3) hlt]
    have e0 : (read_idx (q / 3)) % 3 = 0 := by simp only [FormalRV.BQAlgo.read_idx]; omega
    have e1 : (read_idx (q / 3)) / 3 = q / 3 := by simp only [FormalRV.BQAlgo.read_idx]; omega
    simp [adder_input_F, e0, e1]
  · rcases Nat.lt_or_ge (q % 3) 2 with h1' | h1'
    · have he : q % 3 = 1 := by omega
      have hk : q = target_idx (q / 3) := by simp only [FormalRV.BQAlgo.target_idx]; omega
      have hlt : q / 3 < (m + 1) + 2 := by omega
      have hlt2 : q / 3 < m + 2 := by omega
      rw [hk, addConstShape_target_bit_of_agrees env aenv WE dE (m + 1) d v s hW' hW'' hd hWk'
            hAND hmz hdlt hvlt hagr' (q / 3) hlt]
      have e0 : (target_idx (q / 3)) % 3 = 1 := by simp only [FormalRV.BQAlgo.target_idx]; omega
      have e1 : (target_idx (q / 3)) / 3 = q / 3 := by simp only [FormalRV.BQAlgo.target_idx]; omega
      simp only [adder_input_F, e0, e1, hlt2, decide_true, Bool.true_and]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt2, Bool.true_and]
    · have he : q % 3 = 2 := by omega
      have hk : q = carry_idx (q / 3) := by simp only [FormalRV.BQAlgo.carry_idx]; omega
      have hlt : q / 3 < (m + 1) + 2 := by omega
      rw [hk, addConstShape_carry_clean_of_agrees env aenv WE dE (m + 1) d v s hW' hW'' hd hWk'
            hAND hmz hdlt hvlt hagr' (q / 3) hlt]
      have e0 : (carry_idx (q / 3)) % 3 = 2 := by simp only [FormalRV.BQAlgo.carry_idx]; omega
      simp only [adder_input_F, e0]

/-- **★★★★★★ LEVEL `n`'s POST-STATE IS LEVEL `n−1`'s AGREEMENT.**  Exactly the four facts
    `condAddShape_post` produces, turned into the bounded hypothesis §4f's chain consumes.

    ⇒ With this, `hstep` is discharged: §4f supplies the step's conclusion, §4c matches the readout,
    §4d places the windows, and §4g carries the state from one level to the next. -/
theorem post_agrees_at_next_level (n pc v : Nat) (f : Nat → Bool)
    (hreads : ∀ i, i < n + 2 → f (read_idx i) = false)
    (hcarries : ∀ i, i < n + 2 → f (carry_idx i) = false)
    (htargets : ∀ i, i < n + 2 → f (target_idx i) = (pc + v).testBit i) :
    ∀ q, q < 3 * n + 3 → f q = adder_input_F (n + 1) 0 ((pc + v) % 2 ^ (n + 1)) q := by
  intro q hq
  by_cases h3 : q % 3 = 0
  · -- read wire: false on both sides
    have hk : q = read_idx (q / 3) := by simp only [FormalRV.BQAlgo.read_idx]; omega
    have hlt : q / 3 < n + 2 := by omega
    rw [hk, hreads (q / 3) hlt]
    have e0 : (read_idx (q / 3)) % 3 = 0 := by simp only [FormalRV.BQAlgo.read_idx]; omega
    have e1 : (read_idx (q / 3)) / 3 = q / 3 := by simp only [FormalRV.BQAlgo.read_idx]; omega
    simp [adder_input_F, e0, e1]
  · rcases Nat.lt_or_ge (q % 3) 2 with h1' | h1'
    · -- target wire: the truncation is invisible below `n+1`
      have he : q % 3 = 1 := by omega
      have hk : q = target_idx (q / 3) := by simp only [FormalRV.BQAlgo.target_idx]; omega
      have hlt : q / 3 < n + 2 := by omega
      have hlt2 : q / 3 < n + 1 := by
        simp only [FormalRV.BQAlgo.target_idx] at hk; omega
      rw [hk, htargets (q / 3) hlt]
      have e0 : (target_idx (q / 3)) % 3 = 1 := by simp only [FormalRV.BQAlgo.target_idx]; omega
      have e1 : (target_idx (q / 3)) / 3 = q / 3 := by simp only [FormalRV.BQAlgo.target_idx]; omega
      simp only [adder_input_F, e0, e1, hlt2, decide_true, Bool.true_and]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt2, Bool.true_and]
    · -- carry wire: false on both sides
      have he : q % 3 = 2 := by omega
      have hk : q = carry_idx (q / 3) := by simp only [FormalRV.BQAlgo.carry_idx]; omega
      have hlt : q / 3 < n + 2 := by omega
      rw [hk, hcarries (q / 3) hlt]
      have e0 : (carry_idx (q / 3)) % 3 = 2 := by simp only [FormalRV.BQAlgo.carry_idx]; omega
      simp only [adder_input_F, e0]

/-- ★★ **THE TRANSFER IS NOT VACUOUS.**  Its target-wire clause is where the content is: it moves a
    value stated at width `n+2` to one truncated at `n+1`, and those are different numbers whenever
    the quotient bit is set.  At `n = 1`, `pc + v = 5`: width-2 truncation gives `1`, and bit 2 of
    `5` is `true` while `1`'s is `false` — so the clause is doing work below `n+1` only, which is
    exactly why §4d's window bound is required. -/
theorem transfer_truncates_at_the_quotient_bit :
    (5 : Nat) % 2 ^ 2 = 1 ∧ Nat.testBit 5 2 = true ∧ Nat.testBit 1 2 = false :=
  ⟨rfl, rfl, rfl⟩

/-- **★★★★★★ FOLD TRANSFER WITH AN INDEXED INVARIANT.**  The general form: any predicate on
    `(level, state, value)` preserved by one step is preserved by the fold.

    ⇒ Instantiated with the ADDER-INPUT AGREEMENT this is what `hstep` should have been:
    `Inv t st x := ∀ q < 3(D−t)+3 → st.1 (q+d) = adder_input_F (D−t+1) 0 x q`, whose step case is
    exactly §4f (the step's conclusion) followed by §4g (the post-state is the next agreement). -/
theorem foldl_transfer_inv {S : Type} (F : S → Nat → S) (G : Nat → Nat → Nat)
    (Inv : Nat → S → Nat → Prop)
    (hstep : ∀ (t : Nat) (st : S) (x : Nat), Inv t st x → Inv (t + 1) (F st t) (G x t)) :
    ∀ (k : Nat) (st : S) (x : Nat), Inv 0 st x →
      Inv k ((List.range k).foldl F st) ((List.range k).foldl G x) := by
  intro k
  induction k with
  | zero => intro st x h; simpa using h
  | succ k ih =>
      intro st x h
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      exact hstep k _ _ (ih st x h)

/-- ★★ **THE TWO INVARIANTS ARE GENUINELY DIFFERENT.**  Two states can decode identically and still
    disagree on an ancilla wire: here both decode to `0` at width 1, but one has its carry wire set.

    ⇒ A value congruence cannot imply adder-input shape, which is why §4b's `hstep` was mis-shaped.
    ⚠ Three `rfl` value equations rather than a `decide` on the disequality. -/
theorem value_congruence_does_not_imply_shape :
    gidney_target_val 1 (fun _ => false) = 0
  ∧ gidney_target_val 1 (fun q => q == carry_idx 0) = 0
  ∧ (fun q => q == carry_idx 0) (carry_idx 0) = true :=
  ⟨rfl, rfl, rfl⟩

/-- **★★★★★ STAGE 1's POST-STATE OVER THE WHOLE `hag` WINDOW.**  Assembled from the three bounded
    twins at parameter `m+1`, giving the extra index `_clean` cannot reach. -/
theorem stage1_post_agrees
    (env : VarEnv) (aenv : ArrEnv) (WE dE : GExpr) (m d v : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hWa : WE.eval env aenv = m + 3) (hW : WE.eval env = m + 3)
    (hd : ∀ k, dE.eval (("b", k) :: env) = d)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = m + 3)
    (hAND : (loadConstBodyG WE dE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) = true)
    (hdlt : d < 2 ^ (m + 3)) (hvlt : v < 2 ^ (m + 3))
    (hagr : ∀ q, q < 3 * (m + 2) + 3 → s.1 q = adder_input_F (m + 3) 0 v q) :
    ∀ q, q < 3 * (m + 1) + 3 →
      (Circ.denote env aenv
          (Circ.seq (loadConstBodyG WE dE)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
              (loadConstBodyG WE dE))) s).1 q
        = adder_input_F (m + 2) 0 ((d + v) % 2 ^ (m + 2)) q := by
  intro q hq
  have hW' : WE.eval env aenv = (m + 1) + 2 := hWa
  have hW'' : WE.eval env = (m + 1) + 2 := hW
  have hWk' : ∀ k, WE.eval (("k", k) :: env) aenv = (m + 1) + 2 := hWk
  have hagr' : ∀ q, q < 3 * ((m + 1) + 1) + 3 → s.1 q = adder_input_F ((m + 1) + 2) 0 v q := hagr
  by_cases h3 : q % 3 = 0
  · have hk : q = read_idx (q / 3) := by simp only [FormalRV.BQAlgo.read_idx]; omega
    have hlt : q / 3 < (m + 1) + 2 := by omega
    rw [hk, addConstShape_read_clean_of_agrees env aenv WE dE (m + 1) d v s hW' hW'' hd hWk'
          hAND hmz hdlt hvlt hagr' (q / 3) hlt]
    have e0 : (read_idx (q / 3)) % 3 = 0 := by simp only [FormalRV.BQAlgo.read_idx]; omega
    have e1 : (read_idx (q / 3)) / 3 = q / 3 := by simp only [FormalRV.BQAlgo.read_idx]; omega
    simp [adder_input_F, e0, e1]
  · rcases Nat.lt_or_ge (q % 3) 2 with h1' | h1'
    · have he : q % 3 = 1 := by omega
      have hk : q = target_idx (q / 3) := by simp only [FormalRV.BQAlgo.target_idx]; omega
      have hlt : q / 3 < (m + 1) + 2 := by omega
      have hlt2 : q / 3 < m + 2 := by
        simp only [FormalRV.BQAlgo.target_idx] at hk; omega
      rw [hk, addConstShape_target_bit_of_agrees env aenv WE dE (m + 1) d v s hW' hW'' hd hWk'
            hAND hmz hdlt hvlt hagr' (q / 3) hlt]
      have e0 : (target_idx (q / 3)) % 3 = 1 := by simp only [FormalRV.BQAlgo.target_idx]; omega
      have e1 : (target_idx (q / 3)) / 3 = q / 3 := by simp only [FormalRV.BQAlgo.target_idx]; omega
      simp only [adder_input_F, e0, e1, hlt2, decide_true, Bool.true_and]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt2, Bool.true_and]
    · have he : q % 3 = 2 := by omega
      have hk : q = carry_idx (q / 3) := by simp only [FormalRV.BQAlgo.carry_idx]; omega
      have hlt : q / 3 < (m + 1) + 2 := by omega
      rw [hk, addConstShape_carry_clean_of_agrees env aenv WE dE (m + 1) d v s hW' hW'' hd hWk'
            hAND hmz hdlt hvlt hagr' (q / 3) hlt]
      have e0 : (carry_idx (q / 3)) % 3 = 2 := by simp only [FormalRV.BQAlgo.carry_idx]; omega
      simp only [adder_input_F, e0]

/-- ★★ **THE EXTRA INDEX IS REAL.**  `_clean` stops at `3(m+1)+2`; `condAddShape_post` needs
    `3(m+1)+3`.  The gap is exactly `carry_idx (m+1)`, and at `m = 4` that is index `17` while
    `_clean` reaches only `16`. -/
theorem stage1_window_gap_is_one_carry_wire :
    3 * (4 + 1) + 2 = 17 ∧ 3 * (4 + 1) + 3 = 18 ∧ carry_idx 5 = 17 :=
  ⟨rfl, rfl, rfl⟩

/-- **★★★★ THE FLAG IS NOT A READ WIRE.**  `target_idx (m+2) = 3m+7 ≡ 1 (mod 3)`, so it is never
    `3·b`.  ⚠ `condAddShape_post` needs this because a flag on a read wire would be cleared by the
    stage it is meant to control. -/
theorem step_flag_is_not_a_read_wire (m : Nat) : ∀ b, target_idx (m + 2) ≠ 3 * b := by
  intro b
  simp only [FormalRV.BQAlgo.target_idx]
  omega

/-- **★★★★ THE FLAG SITS ABOVE THE BLOCK.**  `3(m+1)+3 = 3m+6 ≤ 3m+7 = target_idx (m+2)`, so the
    conditional-add stage cannot disturb it. -/
theorem step_flag_is_above_the_block (m : Nat) : 3 * (m + 1) + 3 ≤ target_idx (m + 2) := by
  simp only [FormalRV.BQAlgo.target_idx]
  omega

/-- **★★★★ THE ADDED CONSTANT AND THE CARRIED VALUE BOTH FIT.**  `pc = threshold` by the loop's own
    size condition, and the carried value is a residue mod `2^(m+2)`. -/
theorem step_operands_fit (m threshold w : Nat) (hthrlt : threshold < 2 ^ (m + 2)) :
    threshold < 2 ^ (m + 2) ∧ w % 2 ^ (m + 2) < 2 ^ (m + 2) :=
  ⟨hthrlt, Nat.mod_lt _ (Nat.two_pow_pos (m + 2))⟩

/-- ★★ **THE FLAG CONDITIONS ARE TIGHT, NOT SLACK.**  At `m = 4` the block ends at 18 and the flag
    is 19 — adjacent.  One wire lower and `step_flag_is_above_the_block` would fail, so the layout
    is exactly as tight as the theorem requires. -/
theorem flag_sits_immediately_above_the_block :
    3 * (4 + 1) + 3 = 18 ∧ target_idx (4 + 2) = 19 ∧ 19 % 3 = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- **★★★★★★ THE TRANSFER THE CHAIN ACTUALLY NEEDS.**  `condAddShape_post`'s four facts, at the
    width and window the next level's `hagr` asks for.

    ★ No truncation is lost: every index in `q < 3(n+1)+3` is a wire `k ≤ n+1`, and
    `adder_input_F (n+2)` admits `k < n+2` — so the `% 2^(n+2)` is invisible exactly where it is
    read, which is what makes the same-width step sound. -/
theorem post_agrees_same_width (n pc v : Nat) (f : Nat → Bool)
    (hreads : ∀ i, i < n + 2 → f (read_idx i) = false)
    (hcarries : ∀ i, i < n + 2 → f (carry_idx i) = false)
    (htargets : ∀ i, i < n + 2 → f (target_idx i) = (pc + v).testBit i) :
    ∀ q, q < 3 * (n + 1) + 3 → f q = adder_input_F (n + 2) 0 ((pc + v) % 2 ^ (n + 2)) q := by
  intro q hq
  by_cases h3 : q % 3 = 0
  · have hk : q = read_idx (q / 3) := by simp only [FormalRV.BQAlgo.read_idx]; omega
    have hlt : q / 3 < n + 2 := by omega
    rw [hk, hreads (q / 3) hlt]
    have e0 : (read_idx (q / 3)) % 3 = 0 := by simp only [FormalRV.BQAlgo.read_idx]; omega
    have e1 : (read_idx (q / 3)) / 3 = q / 3 := by simp only [FormalRV.BQAlgo.read_idx]; omega
    simp [adder_input_F, e0, e1]
  · rcases Nat.lt_or_ge (q % 3) 2 with h1' | h1'
    · have he : q % 3 = 1 := by omega
      have hk : q = target_idx (q / 3) := by simp only [FormalRV.BQAlgo.target_idx]; omega
      have hlt : q / 3 < n + 2 := by omega
      rw [hk, htargets (q / 3) hlt]
      have e0 : (target_idx (q / 3)) % 3 = 1 := by simp only [FormalRV.BQAlgo.target_idx]; omega
      have e1 : (target_idx (q / 3)) / 3 = q / 3 := by simp only [FormalRV.BQAlgo.target_idx]; omega
      simp only [adder_input_F, e0, e1, hlt, decide_true, Bool.true_and]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
    · have he : q % 3 = 2 := by omega
      have hk : q = carry_idx (q / 3) := by simp only [FormalRV.BQAlgo.carry_idx]; omega
      have hlt : q / 3 < n + 2 := by omega
      rw [hk, hcarries (q / 3) hlt]
      have e0 : (carry_idx (q / 3)) % 3 = 2 := by simp only [FormalRV.BQAlgo.carry_idx]; omega
      simp only [adder_input_F, e0]

/-- ★★ **THE TWO TRANSFERS ARE DIFFERENT, AND ONLY ONE COMPOSES.**  At `n = 4`: §4g reaches window
    `15` at width `5`; §4n reaches window `18` at width `6`.  The chain's next level wants `18` and
    `6`, so §4g falls three wires and one bit short — invisible from either statement alone. -/
theorem the_two_transfers_differ :
    3 * 4 + 3 = 15 ∧ 3 * (4 + 1) + 3 = 18 ∧ 4 + 1 = 5 ∧ 4 + 2 = 6 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §6. ★★★★★ THE WIDENING TRANSFER — found by the kit's SECOND consumer

`post_agrees_same_width` and `post_agrees_at_next_level` cover a stage that keeps or narrows the
register.  `gUnloop2` ASCENDS (`Gidney2025Direct.lean:866`), so between its two stages the state must
agree with a WIDER adder input — its stage 1 runs at width `n` and its stage 2 at width `n+1`.

★ The kit did not have this, and only building `Unloop2CircuitBridge` revealed it: `gLoop2` never
widens, so the gap was invisible from its side.  That is the whole reason to have a second consumer.

★ The proof splits at the block boundary rather than on `q % 3`: BELOW `3(n+1)+3` the post-state is
already known and only the width index changes; AT OR ABOVE it, `condAddShape_post`'s FRAME clause
says the wires are untouched, so the wider agreement is inherited from the INPUT.  ⚠ That is why
`hframe` is a hypothesis — a stage that wrote above its block could not widen. -/

/-- **★★★★★ WIDENING.**  A stage whose post-state agrees with an `(n+2)`-wide adder input below its
    block, and which leaves everything above the block untouched, agrees with an `(n+3)`-wide one —
    provided the value it carries agrees with the wider value on the bits actually present.

    ⇒ This is what an ASCENDING loop needs between its stages, and the descending case never does. -/
theorem post_agrees_widened (n : Nat) (f g : Nat → Bool) (v w : Nat)
    (hlow : ∀ q, q < 3 * (n + 1) + 3 → f q = adder_input_F (n + 2) 0 v q)
    (hframe : ∀ q, 3 * (n + 1) + 3 ≤ q → f q = g q)
    (hgwide : ∀ q, q < 3 * (n + 2) + 3 → g q = adder_input_F (n + 3) 0 w q)
    (hagree : ∀ i, i < n + 2 → v.testBit i = w.testBit i) :
    ∀ q, q < 3 * (n + 2) + 3 → f q = adder_input_F (n + 3) 0 w q := by
  intro q hq
  rcases Nat.lt_or_ge q (3 * (n + 1) + 3) with hlo | hhi
  · -- inside the block: the post-state is known; only the width index moves
    rw [hlow q hlo]
    by_cases h3 : q % 3 = 0
    · simp [adder_input_F, h3]
    · rcases Nat.lt_or_ge (q % 3) 2 with h1 | h1
      · have he : q % 3 = 1 := by omega
        have hlt : q / 3 < n + 2 := by omega
        have hlt2 : q / 3 < n + 3 := by omega
        simp only [adder_input_F, he, hlt, hlt2, decide_true, Bool.true_and]
        exact hagree (q / 3) hlt
      · have he : q % 3 = 2 := by omega
        simp only [adder_input_F, he]
  · -- above the block: untouched, so the wider agreement comes from the input
    rw [hframe q hhi]
    exact hgwide q hq

/-- ★★ **THE WIDENING IS NOT THE SAME-WIDTH TRANSFER.**  At `n = 4` the same-width form reaches
    `q < 18` at width 6; the widening reaches `q < 21` at width 7.  The extra cell is
    `read/target/carry` index 6 — wires 18, 19, 20 — which only the frame clause can supply. -/
theorem widening_reaches_one_cell_further :
    3 * (4 + 1) + 3 = 18 ∧ 3 * (4 + 2) + 3 = 21
  ∧ read_idx 6 = 18 ∧ target_idx 6 = 19 ∧ carry_idx 6 = 20 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Verifier gate -/

#verify_clean addConstShape_carry_clean_of_agrees
#verify_clean addConstShape_clean_of_agrees
#verify_clean addConstShape_read_clean_of_agrees
#verify_clean bandVal_truncates
#verify_clean flag_sits_immediately_above_the_block
#verify_clean foldl_transfer
#verify_clean foldl_transfer_inv
#verify_clean foldl_transfer_mod
#verify_clean gidney_target_val_lt
#verify_clean gidney_target_val_mod
#verify_clean gidney_target_val_truncate
#verify_clean loadConstBodyG_agrees
#verify_clean next_window_covers_reads_and_carries
#verify_clean next_window_holds_exactly_the_next_targets
#verify_clean post_agrees_at_next_level
#verify_clean post_agrees_same_width
#verify_clean post_agrees_widened
#verify_clean widening_reaches_one_cell_further
#verify_clean quotient_bit_outside_next_window
#verify_clean stage1_post_agrees
#verify_clean stage1_window_gap_is_one_carry_wire
#verify_clean step_flag_is_above_the_block
#verify_clean step_flag_is_not_a_read_wire
#verify_clean step_operands_fit
#verify_clean step_register_core
#verify_clean the_two_transfers_differ
#verify_clean transfer_truncates_at_the_quotient_bit
#verify_clean truncation_relates_different_values
#verify_clean value_congruence_does_not_imply_shape
#verify_clean window_separates_at_five

end FormalRV.Shor.ProgramAdapters.Gidney2025.LoopLiftKit
