/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2StepShape — **THE `gUnloop2` STATE-SHAPE STEP:
  STAGE 1's NARROW POST-STATE, WIDENED, THEN STAGE 2 AT FULL WIDTH.**

  Split out of `ModulusArgSwap.lean`.  This block is independent of the modulus-argument swap: it
  is about WIDTH, not about which `GExpr` carries the modulus.

  ⚠ `unloop2Register`'s reference `g` is the FUNCTION `adder_input_F (m+3) 0 (unloop2Register …)`,
  NOT the input state — the input agrees with the PRE-stage-1 value `R`, and `unloop2Register` is
  the POST-stage-1 one.  `narrowing_costs_the_top_slot` and `widening_index_is_forced` are the two
  negative controls that pin the reading down.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.StepAtBinder
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Unloop2.CircuitBridge
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2StepShape

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.Program.Gidney2025Direct (envD)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2CircuitBridge
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder (lvlE lvlEnv)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2CircuitBridge

/-! ## §10. ⚠ THE ONE REMAINING CIRCUIT-SIDE OBLIGATION, NAMED

Everything around `gUnloop2`'s step is now in place: the anchoring (`Unloop2CircuitBridge`), the
value rail (`Unloop2Inverse`, by inversion), the modulus argument (§7), the level evaluation and the
four `Bool` side conditions (§9).

⚠ What is left is ONE theorem: the state-shape post-condition — the analogue of
`Loop2CircuitBridge.step_post_agrees`, saying that from agreement with an `(m+3)`-wide adder input
the inverse step leaves agreement with an `(m+2)`-wide one holding `unloop2StepTwoPhase`.  Its value
half already exists (`Loop2.gUnloop2Step_stages_implement_spec`, parametric in all five `GExpr`s);
what has to be redone is the SHAPE half — `condAddShape_post`'s analogue with the stages in the
opposite order and the first threshold one wire narrower.

⇒ That is the whole of the remaining circuit-side work on this program. -/

/-! ## §11. ★★★★★★ THE LAST CIRCUIT OBLIGATION — `stage1_post_agrees`, WIDTH-PRESERVING

`LoopLiftKit.stage1_post_agrees` concludes at `adder_input_F (m+2) 0 ((d+v) % 2^(m+2))` over window
`3(m+1)+3`: it **NARROWS by one**.  That is right for the forward loop, which DISCARDS the borrow.

⚠ The inverse must KEEP it — `unloop2StepTwoPhase` is `% 2^(n+1) = % 2^(m+3)`.  §11 is the same
`loadConst` stage read at the WIDER window, and it needs no new engine: the three
`addConstShape_*_of_agrees` helpers are already stated with `q / 3 < (m+1)+2 = m+3`, and the wider
window `q < 3(m+2)+3 = 3m+9` still gives `q / 3 ≤ m+2 < m+3`.

★ So the narrowing in `stage1_post_agrees` was a CHOICE of reading, not a limit of the engine.  That
is the whole content of this section, and it is why the residual was one lemma rather than a chain. -/

open FormalRV.BQAlgo (read_idx target_idx carry_idx adder_input_F)
open FormalRV.Shor.ProgramAdapters.Gidney2025.LoopLiftKit
  (addConstShape_read_clean_of_agrees addConstShape_carry_clean_of_agrees)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2 (addConstShape_target_bit_of_agrees)

/-- **★★★★★★ THE UNCONDITIONAL-ADD STAGE, AT FULL WIDTH.**

    From agreement with an `(m+3)`-wide adder input holding `v`, the `loadConst` stage leaves
    agreement with an `(m+3)`-wide one holding `(d + v) % 2^(m+3)` — over the FULL window
    `3(m+2)+3`, with no bit discarded.

    ⇒ This is the piece `gUnloop2`'s state-shape step was missing.  Its stage 1 is
    `Loop2.condAddShape_post` unchanged, its width growth is `LoopLiftKit.post_agrees_widened`
    unchanged, and this is stage 2. -/
theorem stage2_post_agrees_wide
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
    ∀ q, q < 3 * (m + 2) + 3 →
      (Circ.denote env aenv
          (Circ.seq (loadConstBodyG WE dE)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
              (loadConstBodyG WE dE))) s).1 q
        = adder_input_F (m + 3) 0 ((d + v) % 2 ^ (m + 3)) q := by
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
      have hlt2 : q / 3 < m + 3 := by omega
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

/-- ⚠★★★ **THE NARROWING WAS A CHOICE, AND HERE IS THE WIRE IT COST.**  At `m = 4` the narrow reading
    stops at index `3·5+3 = 18` while the wide one reaches `3·6+3 = 21`; the three wires between are
    slot `6`'s read/target/carry — exactly the register's top bit, which the forward loop discards
    and the inverse must keep. -/
theorem narrowing_costs_the_top_slot :
    3 * (4 + 1) + 3 = 18 ∧ 3 * (4 + 2) + 3 = 21
  ∧ read_idx 6 = 18 ∧ target_idx 6 = 19 ∧ carry_idx 6 = 20 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


/-! ## §13. ★★★★★★ THE WIDTH-CRITICAL JOIN — widening, then stage 2

Steps 3 and 4 of the `gUnloop2` recipe, composed.  ⚠ This is where the index matching bites:
`post_agrees_widened` must be taken at `n := m`, NOT `m+1` — at `m` it maps stage 1's output window
`3(m+1)+3` to stage 2's input window `3(m+2)+3` and width `m+2` to `m+3`; at `m+1` it overshoots by
a slot.  Composing them here fixes that choice once so no caller can get it wrong. -/

/-- **★★★★★★ FROM STAGE 1's NARROW POST-STATE TO STAGE 2's FULL-WIDTH OUTPUT.**

    `post_agrees_widened` supplies `stage2_post_agrees_wide`'s `hagr` exactly — the frame `g` carries
    the top slot that stage 1 never touched, which is the CLEANLINESS the inverse loop needs and the
    forward loop did not. -/
theorem widen_then_stage2 (env : VarEnv) (aenv : ArrEnv) (WE dE : GExpr) (m d v w : Nat)
    (f g c : Nat → Bool)
    (hWa : WE.eval env aenv = m + 3) (hW : WE.eval env = m + 3)
    (hd : ∀ k, dE.eval (("b", k) :: env) = d)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = m + 3)
    (hAND : (loadConstBodyG WE dE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) = true)
    (hdlt : d < 2 ^ (m + 3)) (hwlt : w < 2 ^ (m + 3))
    (hlow : ∀ q, q < 3 * (m + 1) + 3 → f q = adder_input_F (m + 2) 0 v q)
    (hframe : ∀ q, 3 * (m + 1) + 3 ≤ q → f q = g q)
    (hgwide : ∀ q, q < 3 * (m + 2) + 3 → g q = adder_input_F (m + 3) 0 w q)
    (hagree : ∀ i, i < m + 2 → v.testBit i = w.testBit i) :
    ∀ q, q < 3 * (m + 2) + 3 →
      (Circ.denote env aenv
          (Circ.seq (loadConstBodyG WE dE)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
              (loadConstBodyG WE dE))) (f, c)).1 q
        = adder_input_F (m + 3) 0 ((d + w) % 2 ^ (m + 3)) q :=
  stage2_post_agrees_wide env aenv WE dE m d w (f, c) hWa hW hd hWk hAND hmz hdlt hwlt
    (FormalRV.Shor.ProgramAdapters.Gidney2025.LoopLiftKit.post_agrees_widened
      m f g v w hlow hframe hgwide hagree)

/-- ⚠★★★★ **THE `n := m` CHOICE IS FORCED.**  At `m = 4`: stage 1 ends at `3·5+3 = 18` and stage 2
    reads to `3·6+3 = 21`, so the widening must go `18 ↦ 21`.  Taking `post_agrees_widened` at `m+1`
    would go `21 ↦ 24` — past the register entirely. -/
theorem widening_index_is_forced :
    3 * (4 + 1) + 3 = 18 ∧ 3 * (4 + 2) + 3 = 21 ∧ 3 * (4 + 3) + 3 = 24 :=
  ⟨rfl, rfl, rfl⟩


/-! ## §15. THE `gUnloop2` STATE-SHAPE STEP, ASSEMBLED

Steps 1-4 of the recipe.  The hypotheses `hread`/`hcarry`/`htgt`/`hfr` are EXACTLY
`Loop2.condAddShape_post`'s four conclusions, so this is the join and not a restatement.

Two things the forward loop never needed, both predicted by the numerical study:

  * `hclean` -- the state above the register must be clear.  `post_agrees_widened`'s `hframe` is
    unbounded above, and beyond `3(m+2)+3` the reference is `false`, so the state has to be too.
    This is the CLEAN SLOT.
  * the reference `g` is the FUNCTION `adder_input_F (m+3) 0 (unloop2Register ...)`, NOT the input state -- the
    input agrees with the PRE-stage-1 value `R`, and `unloop2Register` is the POST-stage-1 one. -/

/-- The value stage 1 leaves in the low `m+2` wires: the gated add-back of `2^(m+2) - threshold`. -/
def unloop2LowWord (m threshold R : Nat) : Nat :=
  (if R.testBit (m + 2) then 2 ^ (m + 2) - threshold else 0) + R % 2 ^ (m + 2)

/-- The register stage 2 sees: stage 1's low word, plus the top bit stage 1 did not touch. -/
def unloop2Register (m threshold R : Nat) : Nat :=
  unloop2LowWord m threshold R % 2 ^ (m + 2) + (if R.testBit (m + 2) then 2 ^ (m + 2) else 0)

theorem unloop2Register_mod_eq (m threshold R : Nat) :
    unloop2Register m threshold R % 2 ^ (m + 2) = unloop2LowWord m threshold R % 2 ^ (m + 2) := by
  show (unloop2LowWord m threshold R % 2 ^ (m + 2)
      + (if R.testBit (m + 2) then 2 ^ (m + 2) else 0)) % 2 ^ (m + 2) = _
  split <;> simp [Nat.add_mod_right]

/-- `unloop2Register`'s low bits are stage 1's. -/
theorem unloop2Register_testBit_low (m threshold R : Nat) (i : Nat) (hi : i < m + 2) :
    (unloop2Register m threshold R).testBit i = (unloop2LowWord m threshold R).testBit i := by
  have e : ∀ x : Nat, x.testBit i = (x % 2 ^ (m + 2)).testBit i := by
    intro x; rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  rw [e (unloop2Register m threshold R), e (unloop2LowWord m threshold R), unloop2Register_mod_eq]

/-- `unloop2Register`'s top bit is the input's top bit -- the slot stage 1 leaves alone. -/
theorem unloop2Register_testBit_top (m threshold R : Nat) :
    (unloop2Register m threshold R).testBit (m + 2) = R.testBit (m + 2) := by
  have hlt : unloop2LowWord m threshold R % 2 ^ (m + 2) < 2 ^ (m + 2) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases h : R.testBit (m + 2)
  · show (unloop2LowWord m threshold R % 2 ^ (m + 2)
        + (if R.testBit (m + 2) then 2 ^ (m + 2) else 0)).testBit (m + 2) = _
    rw [if_pos h, h]
    have hdiv : (unloop2LowWord m threshold R % 2 ^ (m + 2) + 2 ^ (m + 2)) / 2 ^ (m + 2) = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt]
    simp [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  · show (unloop2LowWord m threshold R % 2 ^ (m + 2)
        + (if R.testBit (m + 2) then 2 ^ (m + 2) else 0)).testBit (m + 2) = _
    have h' : R.testBit (m + 2) = false := by simpa using h
    rw [if_neg h, Nat.add_zero, h']
    simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]

theorem unloop2Register_lt (m threshold R : Nat) : unloop2Register m threshold R < 2 ^ (m + 3) := by
  have h1 : unloop2LowWord m threshold R % 2 ^ (m + 2) < 2 ^ (m + 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : (if R.testBit (m + 2) then 2 ^ (m + 2) else 0) ≤ 2 ^ (m + 2) := by split <;> simp
  have h3 : (2 : Nat) ^ (m + 3) = 2 ^ (m + 2) + 2 ^ (m + 2) := by rw [pow_succ]; ring
  show unloop2LowWord m threshold R % 2 ^ (m + 2)
      + (if R.testBit (m + 2) then 2 ^ (m + 2) else 0) < 2 ^ (m + 3)
  omega

/-- **THE INVERSE STEP'S POST-STATE, FROM STAGE 1's FOUR FACTS.**

    Given `condAddShape_post`'s output for stage 1 and a clean register top, the unconditional-add
    stage leaves agreement with an `(m+3)`-wide adder input holding `(threshold + unloop2Register) % 2^(m+3)`.

    This is the composition `gUnloop2`'s fold was missing. -/
theorem u2_step_post_agrees_of_stage1
    (env : VarEnv) (aenv : ArrEnv) (WE dE : GExpr) (m threshold R : Nat)
    (f c g0 : Nat → Bool)
    (hWa : WE.eval env aenv = m + 3) (hW : WE.eval env = m + 3)
    (hd : ∀ k, dE.eval (("b", k) :: env) = threshold)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = m + 3)
    (hAND : (loadConstBodyG WE dE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) = true)
    (hthr : threshold < 2 ^ (m + 3))
    (hread : ∀ i, i < m + 2 → f (read_idx i) = false)
    (hcarry : ∀ i, i < m + 2 → f (carry_idx i) = false)
    (htgt : ∀ i, i < m + 2 → f (target_idx i) = (unloop2LowWord m threshold R).testBit i)
    (hfr : ∀ q, 3 * (m + 1) + 3 ≤ q → f q = g0 q)
    (hg0 : ∀ q, q < 3 * (m + 2) + 3 → g0 q = adder_input_F (m + 3) 0 R q)
    (hclean : ∀ q, 3 * (m + 2) + 3 ≤ q → g0 q = false) :
    ∀ q, q < 3 * (m + 2) + 3 →
      (Circ.denote env aenv
          (Circ.seq (loadConstBodyG WE dE)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
              (loadConstBodyG WE dE))) (f, c)).1 q
        = adder_input_F (m + 3) 0 ((threshold + unloop2Register m threshold R) % 2 ^ (m + 3)) q := by
  have hlow : ∀ q, q < 3 * (m + 1) + 3 → f q = adder_input_F (m + 2) 0 (unloop2LowWord m threshold R) q := by
    intro q hq
    by_cases h3 : q % 3 = 0
    · have hk : q = read_idx (q / 3) := by simp only [FormalRV.BQAlgo.read_idx]; omega
      have hlt : q / 3 < m + 2 := by omega
      rw [hk, hread (q / 3) hlt]
      have e0 : (read_idx (q / 3)) % 3 = 0 := by simp only [FormalRV.BQAlgo.read_idx]; omega
      simp [adder_input_F, e0]
    · rcases Nat.lt_or_ge (q % 3) 2 with h1 | h1
      · have hk : q = target_idx (q / 3) := by simp only [FormalRV.BQAlgo.target_idx]; omega
        have hlt : q / 3 < m + 2 := by omega
        rw [hk, htgt (q / 3) hlt]
        have e0 : (target_idx (q / 3)) % 3 = 1 := by simp only [FormalRV.BQAlgo.target_idx]; omega
        have e1 : (target_idx (q / 3)) / 3 = q / 3 := by
          simp only [FormalRV.BQAlgo.target_idx]; omega
        simp [adder_input_F, e0, e1, hlt]
      · have hk : q = carry_idx (q / 3) := by simp only [FormalRV.BQAlgo.carry_idx]; omega
        have hlt : q / 3 < m + 2 := by omega
        rw [hk, hcarry (q / 3) hlt]
        have e0 : (carry_idx (q / 3)) % 3 = 2 := by simp only [FormalRV.BQAlgo.carry_idx]; omega
        simp [adder_input_F, e0]
  have hframe : ∀ q, 3 * (m + 1) + 3 ≤ q →
      f q = adder_input_F (m + 3) 0 (unloop2Register m threshold R) q := by
    intro q hq
    rw [hfr q hq]
    rcases Nat.lt_or_ge q (3 * (m + 2) + 3) with hlt | hge
    · rw [hg0 q hlt]
      have hqd : q / 3 = m + 2 := by omega
      by_cases h3 : q % 3 = 0
      · simp [adder_input_F, h3]
      · rcases Nat.lt_or_ge (q % 3) 2 with h1 | h1
        · have he : q % 3 = 1 := by omega
          simp only [adder_input_F, he, hqd]
          rw [unloop2Register_testBit_top]
        · have he : q % 3 = 2 := by omega
          simp [adder_input_F, he]
    · rw [hclean q hge]
      have hqd : ¬ (q / 3 < m + 3) := by omega
      by_cases h3 : q % 3 = 0
      · simp [adder_input_F, h3, hqd]
      · rcases Nat.lt_or_ge (q % 3) 2 with h1 | h1
        · have he : q % 3 = 1 := by omega
          simp [adder_input_F, he, hqd]
        · have he : q % 3 = 2 := by omega
          simp [adder_input_F, he]
  exact widen_then_stage2 env aenv WE dE m threshold (unloop2LowWord m threshold R) (unloop2Register m threshold R)
    f (adder_input_F (m + 3) 0 (unloop2Register m threshold R)) c hWa hW hd hWk hAND hmz hthr
    (unloop2Register_lt m threshold R) hlow hframe (fun q _ => rfl)
    (fun i hi => (unloop2Register_testBit_low m threshold R i hi).symm)


/-!## §16. Verifier gate -/

/-! ## Verifier gate -/

#verify_clean stage2_post_agrees_wide
#verify_clean narrowing_costs_the_top_slot
#verify_clean widen_then_stage2
#verify_clean widening_index_is_forced
#verify_clean unloop2Register_mod_eq
#verify_clean unloop2Register_testBit_low
#verify_clean unloop2Register_testBit_top
#verify_clean unloop2Register_lt
#verify_clean u2_step_post_agrees_of_stage1

end FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2StepShape
