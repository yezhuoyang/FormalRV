/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2LitCallSite — **THE §5.2 ARROW, AT A MODULUS
  WAYPOINT THAT THE SHIPPED ENVIRONMENTS CAN ACTUALLY SATISFY.**

  ## The defect this file repairs

  `Loop2ShippedCallSite.gLoop2_least_residue_at_shipped_args` is the §5.2 circuit→model arrow at the
  program's own call site (`Gidney2025Direct.lean:1318`, modulus `idx "Pm1" i`).  It carries both

      hmm : 0 < mm                                   and
      hm0 : (GExpr.var "modulus").eval env = mm

  and `GExpr.eval` sends an unbound `.var` to `0` (`GateLang.lean:57`).  **No shipped `VarEnv` binds
  `"modulus"`** — not `smallD`, not `rsaD`, not `layoutD`.  So at either shipped configuration the
  two hypotheses are contradictory and the arrow is VACUOUS there.  That is proved, at both
  environments, in `Audit/Gidney2025/CompressionShippedGap.lean`
  (`no_shipped_instantiation_at_smallD` / `_at_rsaD`); this file does not re-litigate it.

  ## Why the waypoint was a free choice

  `Loop2StepAtBinder` §7 shows that `step_post_agrees` is unsatisfiable at an `.idx` modulus
  argument — `Circ.applyNat` carries no `ArrEnv`, and `applyNatDefined` has an explicit
  `arrSyms.isEmpty` guard.  What the chain therefore needs of the modulus argument is that it be
  **`ArrEnv`-free**.  `GExpr.var "modulus"` is one such expression.  **`GExpr.lit mm` is another**,
  and it is strictly better at every point the chain touches the argument:

    (a) avoidance — `AvoidsVar (GExpr.lit mm) x` for EVERY `x`, since a literal has no free vars;
    (b) evaluation — `(GExpr.lit mm).eval env aenv = mm` is `rfl` at EVERY environment, so no
        binding is needed and no `hm0` hypothesis survives;
    (c) the `applyNatDefined` guards — `GExpr.arrSyms (.lit _) = []` exactly as for `.var`, so the
        two `Bool` side conditions are `rfl` exactly as before.

  ⇒ §§1–6 re-run `Loop2StepAtBinder` §§1–6 at `GExpr.lit mm`.  Nothing new is proved about the
  circuit; what changes is that **`hm0` disappears from the hypothesis list** rather than becoming
  unsatisfiable.

  ## What is new

  §7 transports the shipped `idx "Pm1" i` call to the `lit` call with the EXISTING
  `Loop2ShippedCallSite.gLoop2StepInlined_denote_congr` + `foldl_congr_step` — the same bridge, aimed
  at a different target.  §8 is the point of the exercise: the arrow **instantiated at `smallD`**,
  with every environment hypothesis discharged by `rfl` and the remaining ones exhibited as
  SATISFIED (§9), so the result is known non-vacuous.  §10 is the discriminating control.

  ⚠ **The one residual, stated plainly.**  `hs0 : BandInv d D cl 0 s x₀` — that the loop's INPUT
  state already agrees with a `D`-wide adder input holding `x₀` — is not discharged from the
  program.  It is `gLoop1`'s postcondition (backbone §5.1 arrow (1)), which is OPEN.  §9 shows the
  predicate is satisfiable and gives an explicit witness, which makes §8 non-vacuous; it does NOT
  show that the state `gLoop1` leaves is that witness.  Those are different claims and §9 says so.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.ShippedCallSite
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2LitCallSite

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircMzFragment (AvoidsVar eval_cons_of_avoids)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2CircuitBridge
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value (loop2Step pyLoop2_eq_fold)
open FormalRV.BQAlgo (target_idx adder_input_F)
open FormalRV.Shor.ProgramAdapters.Gidney2025.LoopLiftKit (foldl_transfer_inv)
open FormalRV.Shor.Program.Gidney2025Direct (envD pyLoop2 smallD arrsD)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder
  (lvlE lvlEnv lvlE_eval lvlE_avoids_b lvlE_avoids_k cl_avoids_b BandInvB threshold_lt
   width_agrees level_deep_enough)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2ShippedCallSite
  (gLoop2StepInlined_denote_congr)
open FormalRV.Shor.ProgramAdapters.DenoteCongruence (foldl_congr_step)

/-! ## §1. ★★★ THE LITERAL MODULUS — the three things the chain asks of the argument

Each is the `GExpr.lit` counterpart of a fact `Loop2StepAtBinder` had to prove (or assume) for
`GExpr.var "modulus"`, and each is strictly cheaper. -/

/-- ★★★★★ **(b) A LITERAL EVALUATES TO ITSELF AT EVERY ENVIRONMENT.**  ⚠ This is the whole repair:
    the `var "modulus"` waypoint needed a BINDING, and no shipped `VarEnv` supplies one. -/
theorem lit_eval (mm : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.lit mm).eval env aenv = mm := rfl

/-- ★★★ **(a) A LITERAL AVOIDS EVERY BINDER** — so the `b`/`k`/`t` push-through side conditions
    `Loop2StepAtBinder` §1 proves one at a time hold uniformly. -/
theorem lit_avoids (mm : Nat) (x : String) : AvoidsVar (GExpr.lit mm) x := by
  simp [AvoidsVar, GExpr.freeVars]

/-- ★★★★ **(c) A LITERAL IS `ArrEnv`-FREE** — the property `Loop2StepAtBinder` §7 identifies as what
    the `applyNat` sub-rail actually requires, and the reason `.idx` cannot be used directly. -/
theorem lit_arrSyms (mm : Nat) : (GExpr.lit mm).arrSyms = [] := rfl

/-! ## §2. ★★ THE TWO `Bool` SIDE CONDITIONS, AT THE LITERAL

`Loop2StepAtBinder` §2's `rfl`s, restated at `GExpr.lit mm`.  ⚠ They are `rfl` for the same reason
they were there — `applyNatDefined` inspects `arrSyms`, and §1(c) says a literal contributes none. -/

theorem loadConstBody_applyNatDefined_at_lit (mm : Nat) :
    (loadConstBodyG (g2WidthHiG lvlE)
      (g2ThresholdG lvlE (GExpr.var "cl") (GExpr.lit mm))).applyNatDefined = true := rfl

theorem prepMaskedPBody_applyNatDefined_at_lit (mm : Nat) :
    (prepMaskedPBodyG lvlE (g2ModulusG lvlE (GExpr.var "cl") (GExpr.lit mm))
      (g2FlagG lvlE)).applyNatDefined = true := rfl

/-! ## §3. ★★★★★★ `step_post_agrees` AT THE LOOP BINDER, WITH A LITERAL MODULUS

`Loop2StepAtBinder.step_post_agrees_at_binder` with `GExpr.var "modulus"` replaced by
`GExpr.lit mm`.  ⚠ Note what is GONE from the hypothesis list: `hm0`.  The modulus value is carried
by the expression itself, so no environment has to supply it. -/

/-- **★★★★★★ THE SHIPPED STEP, AT THE LEVEL THE LOOP SUPPLIES AND AT A LITERAL MODULUS.** -/
theorem step_post_agrees_at_binder_lit
    (env : VarEnv) (aenv : ArrEnv) (D cl mm d t : Nat) (v : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hlvl : 2 ≤ D - 1 - t)
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (hthr : 0 < mm * 2 ^ (D - 1 - t - cl))
    (hthrlt : mm * 2 ^ (D - 1 - t - cl) < 2 ^ (D - 1 - t))
    (hvlt : v < 2 ^ (D - 1 - t + 1))
    (hagr : ∀ q, q < 3 * (D - 1 - t) + 3 →
      s.1 (q + d) = adder_input_F (D - 1 - t + 1) 0 v q) :
    ∀ q, q < 3 * ((D - 1 - t - 2) + 1) + 3 →
      (Circ.denote (lvlEnv t env) aenv
        (gLoop2StepInlined lvlE (GExpr.var "cl") (GExpr.lit mm)
          (GExpr.var "dlogBase")) s).1 (q + d)
        = adder_input_F ((D - 1 - t - 2) + 2) 0
            (loop2StepTwoPhase ((D - 1 - t - 2) + 2) (mm * 2 ^ (D - 1 - t - cl)) v) q := by
  have hn : (D - 1 - t - 2) + 2 = D - 1 - t := by omega
  have hn3 : (D - 1 - t - 2) + 3 = D - 1 - t + 1 := by omega
  have hlv : lvlE.eval (lvlEnv t env) aenv = D - 1 - t := lvlE_eval env aenv D t hDa
  have hlv0 : lvlE.eval (lvlEnv t env) = D - 1 - t := lvlE_eval env [] D t hD0
  have hlvb : ∀ k, lvlE.eval (("b", k) :: lvlEnv t env) = D - 1 - t := by
    intro k
    rw [eval_cons_of_avoids lvlE lvlE_avoids_b (lvlEnv t env) [] k]; exact hlv0
  have hlvk : ∀ k, lvlE.eval (("k", k) :: lvlEnv t env) aenv = D - 1 - t := by
    intro k
    rw [eval_cons_of_avoids lvlE lvlE_avoids_k (lvlEnv t env) aenv k]; exact hlv
  have hclv : (GExpr.var "cl").eval (lvlEnv t env) = cl := by
    show (GExpr.var "cl").eval (("t", 0 + t) :: env) = cl
    rw [eval_cons_of_avoids (GExpr.var "cl") (by simp [AvoidsVar, GExpr.freeVars]) env [] (0 + t)]
    exact hcl0
  have hclb : ∀ k, (GExpr.var "cl").eval (("b", k) :: lvlEnv t env) = cl := by
    intro k
    rw [eval_cons_of_avoids (GExpr.var "cl") cl_avoids_b (lvlEnv t env) [] k]; exact hclv
  -- ★ THE ONE LINE THE `var "modulus"` VERSION COULD NOT WRITE WITHOUT A BINDING
  have hmb : ∀ k, (GExpr.lit mm).eval (("b", k) :: lvlEnv t env) = mm := fun _ => rfl
  have hdv : (GExpr.var "dlogBase").eval (lvlEnv t env) aenv = d := by
    show (GExpr.var "dlogBase").eval (("t", 0 + t) :: env) aenv = d
    rw [eval_cons_of_avoids (GExpr.var "dlogBase") (by simp [AvoidsVar, GExpr.freeVars]) env aenv
      (0 + t)]
    exact hda
  exact step_post_agrees (lvlEnv t env) aenv lvlE (GExpr.var "cl") (GExpr.lit mm)
    (GExpr.var "dlogBase") (D - 1 - t - 2) (mm * 2 ^ (D - 1 - t - cl)) v d s
    hdv
    (by show lvlE.eval (lvlEnv t env) aenv + 1 = _; rw [hlv]; omega)
    (by show lvlE.eval (lvlEnv t env) + 1 = _; rw [hlv0]; omega)
    (by
      intro k
      show 2 ^ (lvlE.eval (("b", k) :: lvlEnv t env) + 1)
          - (GExpr.lit mm).eval (("b", k) :: lvlEnv t env)
            * 2 ^ (lvlE.eval (("b", k) :: lvlEnv t env)
              - (GExpr.var "cl").eval (("b", k) :: lvlEnv t env)) = _
      rw [hlvb k, hmb k, hclb k, hn3])
    (by
      intro k
      show lvlE.eval (("k", k) :: lvlEnv t env) aenv + 1 = _
      rw [hlvk k]; omega)
    (loadConstBody_applyNatDefined_at_lit mm)
    FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder.admBody_mzFragment_at_lvlE
    (by rw [hlv]; omega) (by rw [hlv0]; omega)
    (by
      intro k
      show (GExpr.lit mm).eval (("b", k) :: lvlEnv t env)
          * 2 ^ (lvlE.eval (("b", k) :: lvlEnv t env)
            - (GExpr.var "cl").eval (("b", k) :: lvlEnv t env)) = _
      rw [hlvb k, hmb k, hclb k])
    (by
      intro k
      show 0 + (3 * lvlE.eval (("b", k) :: lvlEnv t env) + 1) = _
      rw [hlvb k, hn]; simp [target_idx])
    (by intro k; rw [hlvk k]; omega)
    (prepMaskedPBody_applyNatDefined_at_lit mm)
    FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder.ancBody_mzFragment_at_lvlE
    hthr (by rw [hn]; exact hthrlt) (by rw [hn3]; exact hvlt)
    (by rw [hn, hn3]; exact hagr)

/-! ## §4. ★★★★★★ `BandInv`'s STEP, AT THE LITERAL

`Loop2CircuitBridge.bandInv_step_from_circuit` is itself stated at `GExpr.var "modulus"`, so it has
to be re-run here too.  ★ Its proof consumes the circuit ONLY through `hstepthm`, whose subject and
the conclusion's subject are the same term — so the argument is unchanged and only the term moves. -/

theorem bandInv_step_from_circuit_lit
    (env : VarEnv) (aenv : ArrEnv) (D cl mm d t : Nat) (x : Nat)
    (st : (Nat → Bool) × (Nat → Bool))
    (hlvl : 2 ≤ D - 1 - t) (htD : t + 1 ≤ D - cl) (hcl : cl ≤ D)
    (hthr : 0 < mm * 2 ^ (D - 1 - t - cl))
    (hthrle : mm * 2 ^ (D - 1 - t - cl) ≤ 2 ^ (D - 1 - t))
    (hword : x % 2 ^ (D - 1 - t + 1) < 2 * (mm * 2 ^ (D - 1 - t - cl)))
    (hstepthm : ∀ q, q < 3 * ((D - 1 - t - 2) + 1) + 3 →
      (Circ.denote (lvlEnv t env) aenv
        (gLoop2StepInlined lvlE (GExpr.var "cl") (GExpr.lit mm)
          (GExpr.var "dlogBase")) st).1 (q + d)
        = adder_input_F ((D - 1 - t - 2) + 2) 0
            (loop2StepTwoPhase ((D - 1 - t - 2) + 2) (mm * 2 ^ (D - 1 - t - cl))
              (x % 2 ^ (D - 1 - t + 1))) q) :
    BandInv d D cl (t + 1)
      (Circ.denote (lvlEnv t env) aenv
        (gLoop2StepInlined lvlE (GExpr.var "cl") (GExpr.lit mm)
          (GExpr.var "dlogBase")) st)
      (loop2Step cl mm x (D - 1 - t)) := by
  intro _ q hq
  have hn : (D - 1 - t - 2) + 2 = D - 1 - t := by omega
  have hw : D - (t + 1) = D - 1 - t := by omega
  have hb : 3 * (D - 1 - (t + 1)) + 3 = 3 * ((D - 1 - t - 2) + 1) + 3 := by omega
  rw [hb] at hq
  rw [hstepthm q hq, hn, hw]
  congr 2
  rw [← loop2Step_low_is_twoPhase cl mm (D - 1 - t) x hthr hthrle hword]

/-- **★★★★★★ THE FOLD'S STEP, DISCHARGED, AT THE LITERAL.**  `Loop2StepAtBinder.bandInv_step_full`
    with `hm0` gone from the hypothesis list. -/
theorem bandInv_step_full_lit
    (env : VarEnv) (aenv : ArrEnv) (D cl mm d t : Nat) (x : Nat)
    (st : (Nat → Bool) × (Nat → Bool))
    (hcl2 : 2 ≤ cl) (hcl : cl ≤ D)
    (hmm : 0 < mm) (hmmcl : mm < 2 ^ cl)
    (hword : t + 1 ≤ D - cl → x % 2 ^ (D - 1 - t + 1) < 2 * (mm * 2 ^ (D - 1 - t - cl)))
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (hinv : BandInv d D cl t st x) :
    BandInv d D cl (t + 1)
      (Circ.denote (lvlEnv t env) aenv
        (gLoop2StepInlined lvlE (GExpr.var "cl") (GExpr.lit mm)
          (GExpr.var "dlogBase")) st)
      (loop2Step cl mm x (D - 1 - t)) := by
  intro htD
  have hlvl : 2 ≤ D - 1 - t := level_deep_enough D cl t hcl2 hcl htD
  have hw : D - t = D - 1 - t + 1 := width_agrees D cl t hcl htD
  have hthr : 0 < mm * 2 ^ (D - 1 - t - cl) := Nat.mul_pos hmm (Nat.two_pow_pos _)
  have hthrlt : mm * 2 ^ (D - 1 - t - cl) < 2 ^ (D - 1 - t) :=
    threshold_lt cl mm (D - 1 - t) hmmcl (by omega)
  have hagr : ∀ q, q < 3 * (D - 1 - t) + 3 →
      st.1 (q + d) = adder_input_F (D - 1 - t + 1) 0 (x % 2 ^ (D - 1 - t + 1)) q := by
    have h := hinv (by omega)
    rw [hw] at h
    intro q hq
    exact h q (by omega)
  exact bandInv_step_from_circuit_lit env aenv D cl mm d t x st hlvl htD hcl hthr
    (le_of_lt hthrlt) (hword htD)
    (step_post_agrees_at_binder_lit env aenv D cl mm d t (x % 2 ^ (D - 1 - t + 1)) st hlvl
      hDa hD0 hcl0 hda hthr hthrlt (Nat.mod_lt _ (Nat.two_pow_pos _)) hagr) htD

/-- **★★★★★★ THE STRENGTHENED STEP, AT THE LITERAL** — `BandInvB`'s both conjuncts. -/
theorem bandInvB_step_lit
    (env : VarEnv) (aenv : ArrEnv) (D cl mm d t : Nat) (x : Nat)
    (st : (Nat → Bool) × (Nat → Bool))
    (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmm : 0 < mm) (hmmcl : mm < 2 ^ cl)
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (h : BandInvB d D cl mm t st x) :
    BandInvB d D cl mm (t + 1)
      (Circ.denote (lvlEnv t env) aenv
        (gLoop2StepInlined lvlE (GExpr.var "cl") (GExpr.lit mm)
          (GExpr.var "dlogBase")) st)
      (loop2Step cl mm x (D - 1 - t)) := by
  obtain ⟨hband, hbnd⟩ := h
  have hword : t + 1 ≤ D - cl →
      x % 2 ^ (D - 1 - t + 1) < 2 * (mm * 2 ^ (D - 1 - t - cl)) := by
    intro htD
    have hb := hbnd (by omega)
    have he : mm * 2 ^ (D - t - cl) = 2 * (mm * 2 ^ (D - 1 - t - cl)) := by
      rw [show D - t - cl = (D - 1 - t - cl) + 1 by omega, Nat.pow_succ]; ring
    rw [he] at hb
    have hw : D - t = D - 1 - t + 1 := by omega
    rw [hw] at hb
    exact hb
  refine ⟨bandInv_step_full_lit env aenv D cl mm d t x st hcl2 hcl hmm hmmcl hword
    hDa hD0 hcl0 hda hband, ?_⟩
  intro htD
  have hn : D - (t + 1) = D - 1 - t := by omega
  have hcln : cl ≤ D - 1 - t := by omega
  have hthr : mm * 2 ^ (D - 1 - t - cl) < 2 ^ (D - 1 - t) :=
    threshold_lt cl mm (D - 1 - t) hmmcl hcln
  have hu : x % 2 ^ (D - 1 - t + 1) < 2 * (mm * 2 ^ (D - 1 - t - cl)) := hword htD
  rw [hn]
  rcases FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value.loop2Step_lt
      cl mm (D - 1 - t) x hthr hu with hgood | hzero
  · exact hgood
  · exact absurd hzero (by
      have : 0 < mm * 2 ^ (D - 1 - t - cl) := Nat.mul_pos hmm (Nat.two_pow_pos _)
      omega)

/-! ## §5. ★★★★ THE LOOP, AT THE LITERAL — the expansion and its fold -/

/-- ★★★★ **THE `gLoop2` CALL WITH A LITERAL MODULUS EXPANDS TO THE SAME LOOP.**  By `rfl`, exactly
    as `Loop2CircuitBridge.expand_gLoop2_at_program_args` is for the `.idx` argument — `Circ.expand`
    substitutes the argument verbatim, so the shape does not depend on which `GExpr` it is. -/
theorem expand_gLoop2_at_lit (mm : Nat) :
    Circ.expand envD 7 (Circ.call "gLoop2"
        [GExpr.var "D", GExpr.var "cl", GExpr.lit mm,
         GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)
      = Circ.forRange "t" (GExpr.lit 0) (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
          (gLoop2StepInlined lvlE (GExpr.var "cl") (GExpr.lit mm) (GExpr.var "dlogBase")) := rfl

/-- ★★★★ …and its meaning is the fold of the step's meanings. -/
theorem denote_gLoop2_fold_at_lit (mm : Nat) (env : VarEnv) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.lit mm,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s
      = (List.range ((GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv
            - (GExpr.lit 0).eval env aenv)).foldl
          (fun x k => Circ.denote (("t", (GExpr.lit 0).eval env aenv + k) :: env) aenv
            (gLoop2StepInlined lvlE (GExpr.var "cl") (GExpr.lit mm)
              (GExpr.var "dlogBase")) x) s := by
  rw [expand_gLoop2_at_lit]
  rfl

/-! ## §6. ★★★★★★ THE CHAIN, CLOSED AT THE LITERAL — and `hm0` IS GONE -/

/-- **★★★★★★ THE LITERAL-MODULUS `gLoop2` LOOP CARRIES THE BAND TO THE BOTTOM.**
    `Loop2StepAtBinder.gLoop2_band_invariant_closed` with the modulus waypoint moved. -/
theorem gLoop2_band_invariant_closed_lit
    (env : VarEnv) (aenv : ArrEnv) (D cl mm x0 d : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmm : 0 < mm) (hmmcl : mm < 2 ^ cl)
    (hx0 : x0 < mm * 2 ^ (D - cl))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (hs0 : BandInv d D cl 0 s x0) :
    BandInvB d D cl mm (D - cl)
      (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.lit mm,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s)
      (pyLoop2 D cl mm x0) := by
  rw [denote_gLoop2_fold_at_lit mm env aenv s, pyLoop2_eq_fold]
  show BandInvB d D cl mm (D - cl)
      ((List.range ((GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv
          - (GExpr.lit 0).eval env aenv)).foldl _ s) _
  simp only [hDcl, show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.sub_zero]
  refine foldl_transfer_inv _ (fun x t => loop2Step cl mm x (D - 1 - t)) (BandInvB d D cl mm)
    (fun t st x h => bandInvB_step_lit env aenv D cl mm d t x st hcl2 hcl hmm hmmcl
      hDa hD0 hcl0 hda h)
    (D - cl) s x0 ⟨hs0, ?_⟩
  intro _
  have hlt : x0 < 2 ^ D := by
    have h1 : mm * 2 ^ (D - cl) < 2 ^ cl * 2 ^ (D - cl) :=
      (Nat.mul_lt_mul_right (Nat.two_pow_pos (D - cl))).mpr hmmcl
    have h2 : (2 : Nat) ^ cl * 2 ^ (D - cl) = 2 ^ D := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  rw [Nat.sub_zero, Nat.mod_eq_of_lt hlt]
  exact hx0

/-- **★★★★★★ …AND THE BAND HOLDS THE LEAST RESIDUE — WITH NO `hm0`.**

    Compare `Loop2StepAtBinder.gLoop2_least_residue_closed`: identical conclusion shape, identical
    hypotheses EXCEPT that `hm0 : (GExpr.var "modulus").eval env = mm` is absent.  That is the one
    hypothesis no shipped `VarEnv` can satisfy together with `hmm : 0 < mm`. -/
theorem gLoop2_least_residue_closed_lit
    (env : VarEnv) (aenv : ArrEnv) (D cl mm x0 d : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmm : 0 < mm) (hmmcl : mm < 2 ^ cl)
    (hx0 : x0 < mm * 2 ^ (D - cl))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (hs0 : BandInv d D cl 0 s x0) :
    (∀ q, q < 3 * (D - 1 - (D - cl)) + 3 →
      (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.lit mm,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (q + d)
        = adder_input_F (D - (D - cl)) 0 (pyLoop2 D cl mm x0 % 2 ^ (D - (D - cl))) q)
  ∧ pyLoop2 D cl mm x0 % 2 ^ cl ≡ x0 [MOD mm]
  ∧ pyLoop2 D cl mm x0 % 2 ^ cl < mm := by
  refine ⟨(gLoop2_band_invariant_closed_lit env aenv D cl mm x0 d s hcl2 hcl hmm hmmcl hx0 hDcl
    hDa hD0 hcl0 hda hs0).1 (Nat.le_refl _), ?_, ?_⟩
  · exact (FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value.pyLoop2_correct
      D cl mm x0 hmmcl hcl hx0).1
  · exact (FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value.pyLoop2_correct
      D cl mm x0 hmmcl hcl hx0).2

/-! ## §7. ★★★★★★ THE SHIPPED `idx "Pm1" i` CALL, TRANSPORTED TO THE LITERAL

The EXISTING bridge, aimed at a different target: `gLoop2StepInlined_denote_congr` swaps the modulus
argument at one step, `foldl_congr_step` lifts it through the loop.  ⚠ Note the hypothesis: it is a
fact about the shipped `ArrEnv` ALONE (`arrsD` binds `("Pm1", fun k => pAt k - 1)`), with nothing
asked of the `VarEnv`.  That is the entire difference from
`Loop2ShippedCallSite.gLoop2_shipped_call_denote_eq`, whose second hypothesis `hmod` asks the
`VarEnv` for a `"modulus"` binding that no shipped environment has. -/

theorem gLoop2_shipped_call_denote_eq_lit (env : VarEnv) (aenv : ArrEnv) (i : GExpr) (mm : Nat)
    (hi : ∀ t k, (GExpr.idx "Pm1" i).eval (("b", k) :: ("t", 0 + t) :: env) aenv = mm)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" i,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s
      = Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.lit mm,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s := by
  rw [denote_gLoop2_fold_at_program_args env aenv i s, denote_gLoop2_fold_at_lit mm env aenv s]
  refine foldl_congr_step _ _ _ (fun k _ a => ?_) s
  exact gLoop2StepInlined_denote_congr (("t", (GExpr.lit 0).eval env aenv + k) :: env) aenv
    lvlE (GExpr.var "cl") (GExpr.idx "Pm1" i) (GExpr.lit mm) (GExpr.var "dlogBase")
    (fun j => hi k j) a

/-- **★★★★★★ THE §5.2 ARROW AT THE SHIPPED ARGUMENT LIST, WITH A SATISFIABLE HYPOTHESIS SET.**

    The conclusion is about the call `Gidney2025Direct.lean:1318` actually makes — modulus
    `idx "Pm1" i`.  ⚠ Compare `Loop2ShippedCallSite.gLoop2_least_residue_at_shipped_args`: two
    hypotheses are gone, `hm0` and `hmod`, and they are exactly the two that no shipped `VarEnv`
    can satisfy alongside `hmm : 0 < mm`.  What replaces them is `hi`, a fact about the shipped
    `ArrEnv`, which `arrsD` supplies by `rfl` (§8). -/
theorem gLoop2_least_residue_at_shipped_args_lit
    (env : VarEnv) (aenv : ArrEnv) (D cl mm x0 d : Nat) (i : GExpr)
    (s : (Nat → Bool) × (Nat → Bool))
    (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmm : 0 < mm) (hmmcl : mm < 2 ^ cl)
    (hx0 : x0 < mm * 2 ^ (D - cl))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (hi : ∀ t k, (GExpr.idx "Pm1" i).eval (("b", k) :: ("t", 0 + t) :: env) aenv = mm)
    (hs0 : BandInv d D cl 0 s x0) :
    (∀ q, q < 3 * (D - 1 - (D - cl)) + 3 →
      (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" i,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (q + d)
        = adder_input_F (D - (D - cl)) 0 (pyLoop2 D cl mm x0 % 2 ^ (D - (D - cl))) q)
  ∧ pyLoop2 D cl mm x0 % 2 ^ cl ≡ x0 [MOD mm]
  ∧ pyLoop2 D cl mm x0 % 2 ^ cl < mm := by
  obtain ⟨hband, hcong, hlt⟩ :=
    gLoop2_least_residue_closed_lit env aenv D cl mm x0 d s hcl2 hcl hmm hmmcl hx0 hDcl
      hDa hD0 hcl0 hda hs0
  refine ⟨fun q hq => ?_, hcong, hlt⟩
  rw [gLoop2_shipped_call_denote_eq_lit env aenv i mm hi s]
  exact hband q hq

/-! ## §8. ⚠★★★★★★ THE ACCEPTANCE TEST — THE ARROW AT `smallD`

`env := smallD`, `aenv := arrsD`, `i := GExpr.lit 0`, `mm := 35596`, `D := 20`, `cl := 16`,
`d := 88` (`layoutD`'s `dlogBase`: `3·(24+1)+1+12`).

Every environment hypothesis is discharged by `rfl` — including `hi`, which reads
`("Pm1", fun k => pAt k - 1)` out of `arrsD` and gets `pAt 0 - 1 = 35596`.

⚠ **TWO hypotheses survive, and neither is an environment fact.**
  * `hx0 : x0 < 569536` — the input budget `mm·2^(D−cl) = 35596·2^4`.  It is supplied by
    `CompressionShippedGap.headroom_at_smallD` (`m = 12 < 2^(D−cl) = 16`) plus the dlog sum's own
    width; §9 discharges it at a concrete `x0`.
  * `hs0 : BandInv 88 20 16 0 s x0` — that the loop's INPUT state already holds `x0` in the dlog
    band.  **This is `gLoop1`'s postcondition and it is NOT proved anywhere** (backbone §5.1
    arrow (1) = OPEN).  §9 exhibits a state satisfying it, which makes this theorem non-vacuous;
    it does not show that the state `gLoop1` leaves is that state. -/

theorem gLoop2_least_residue_at_smallD (x0 : Nat) (s : (Nat → Bool) × (Nat → Bool))
    (hx0 : x0 < 569536)
    (hs0 : BandInv 88 20 16 0 s x0) :
    (∀ q, q < 48 →
      (Circ.denote smallD arrsD
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" (GExpr.lit 0),
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (q + 88)
        = adder_input_F 16 0 (pyLoop2 20 16 35596 x0 % 2 ^ 16) q)
  ∧ pyLoop2 20 16 35596 x0 % 2 ^ 16 ≡ x0 [MOD 35596]
  ∧ pyLoop2 20 16 35596 x0 % 2 ^ 16 < 35596 := by
  have hbud : (35596 : Nat) * 2 ^ (20 - 16) = 569536 := by norm_num
  obtain ⟨hband, hcong, hlt⟩ :=
    gLoop2_least_residue_at_shipped_args_lit smallD arrsD 20 16 35596 x0 88 (GExpr.lit 0) s
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
      rfl rfl rfl rfl rfl (fun _ _ => rfl) hs0
  exact ⟨fun q hq => hband q (by omega), hcong, hlt⟩

/-! ## §9. ⚠★★★★★★ NON-VACUITY — the hypothesis set JOINTLY SATISFIED at `smallD`

Mirroring `CompressionShippedGap.satisfiable_at_repaired_env`, but for the WHOLE set rather than one
pair, and at a SHIPPED environment rather than a repaired one.

★ `BandInv` at level 0 is an agreement condition on a state, so a state satisfying it can be
written down: read the adder-input decoder back through the band offset. -/

/-- A state whose dlog band, based at `d`, holds `x0` in the `D`-wide adder-input shape. -/
def bandWitness (d D x0 : Nat) : (Nat → Bool) × (Nat → Bool) :=
  (fun j => adder_input_F D 0 (x0 % 2 ^ D) (j - d), fun _ => false)

/-- ★★★★ **`BandInv`'s LEVEL-0 CONDITION IS SATISFIABLE, AT EVERY OFFSET AND EVERY VALUE.** -/
theorem bandWitness_satisfies (d D cl x0 : Nat) : BandInv d D cl 0 (bandWitness d D x0) x0 := by
  intro _ q _
  show adder_input_F D 0 (x0 % 2 ^ D) (q + d - d) = adder_input_F (D - 0) 0 (x0 % 2 ^ (D - 0)) q
  rw [Nat.add_sub_cancel, Nat.sub_zero]

/-- ⚠★★★★★★ **THE HYPOTHESIS SET OF §8 IS JOINTLY SATISFIED AT `smallD`.**

    This is the anti-vacuity obligation, discharged.  Contrast
    `CompressionShippedGap.no_shipped_instantiation_at_smallD`, which shows the OLD arrow's
    hypothesis set is contradictory at this very environment. -/
theorem hypotheses_jointly_satisfied_at_smallD :
    ∃ (x0 : Nat) (s : (Nat → Bool) × (Nat → Bool)),
      x0 < 569536 ∧ BandInv 88 20 16 0 s x0 ∧ 0 < 35596
      ∧ (GExpr.idx "Pm1" (GExpr.lit 0)).eval smallD arrsD = 35596 :=
  ⟨100000, bandWitness 88 20 100000, by norm_num,
    bandWitness_satisfies 88 20 16 100000, by norm_num, rfl⟩

-- ★ the compression is not the identity at this witness: 100000 mod 35596 = 28808.
#guard pyLoop2 20 16 35596 100000 % 2 ^ 16 == 28808
#guard decide (pyLoop2 20 16 35596 100000 % 2 ^ 16 ≠ 100000)

/-- ⚠★★★★★★ **THE ARROW AT `smallD`, WITH NO HYPOTHESIS AT ALL.**

    §8 instantiated at §9's witness.  A theorem about the frozen `gLoop2` call, at the shipped
    `VarEnv` and the shipped `ArrEnv`, whose statement quantifies over nothing and assumes nothing.

    ⚠ **What it is and is not.**  It IS a non-vacuous instance of the §5.2 arrow at a shipped
    configuration — the thing the `var "modulus"` form cannot have.  It is NOT the end-to-end claim:
    the input state is `bandWitness`, chosen to satisfy `BandInv`, not derived from `gLoop1`.
    Deriving it is backbone §5.1 arrow (1), which is open. -/
theorem gLoop2_least_residue_at_smallD_unconditional :
    (∀ q, q < 48 →
      (Circ.denote smallD arrsD
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" (GExpr.lit 0),
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) (bandWitness 88 20 100000)).1 (q + 88)
        = adder_input_F 16 0 (pyLoop2 20 16 35596 100000 % 2 ^ 16) q)
  ∧ pyLoop2 20 16 35596 100000 % 2 ^ 16 ≡ 100000 [MOD 35596]
  ∧ pyLoop2 20 16 35596 100000 % 2 ^ 16 < 35596 :=
  gLoop2_least_residue_at_smallD 100000 (bandWitness 88 20 100000) (by norm_num)
    (bandWitness_satisfies 88 20 16 100000)

/-! ## §10. ⚠★★★★★ THE DISCRIMINATING CONTROL — the repair is attributable to the waypoint

Per backbone §8(d) a control must fail FOR THIS REASON.  §10 exhibits the SAME hypothesis shape on
both waypoints at the SAME environment: contradictory on `var "modulus"`, inhabited on `lit`. -/

/-- ⚠★★★★★★ **THE `var "modulus"` BRIDGE HYPOTHESIS IS CONTRADICTORY AT `smallD`.**

    This is verbatim the pair `Loop2ShippedCallSite.gLoop2_least_residue_at_shipped_args` carries
    (`hmm` and `hmod`), at the shipped environment.  ⚠ Note it is the BRIDGE hypothesis `hmod`, not
    `hm0` — so the vacuity is not an artefact of one hypothesis: BOTH of the two the repair removes
    are independently unsatisfiable there. -/
theorem var_waypoint_has_no_instance_at_smallD (mm : Nat) (hmm : 0 < mm)
    (hmod : ∀ t k, (GExpr.var "modulus").eval (("b", k) :: ("t", 0 + t) :: smallD) arrsD = mm) :
    False := by
  have h := hmod 0 0
  have h0 : (GExpr.var "modulus").eval (("b", 0) :: ("t", 0 + 0) :: smallD) arrsD = 0 := rfl
  omega

/-- ★★★★★★ **AND THE `lit` WAYPOINT'S COUNTERPART IS INHABITED AT THE SAME ENVIRONMENT.**

    Same shape, same environment, opposite verdict — so the repair is attributable to the choice of
    waypoint and to nothing else. -/
theorem lit_waypoint_has_the_instance_at_smallD :
    0 < 35596
  ∧ ∀ t k : Nat, (GExpr.lit 35596).eval (("b", k) :: ("t", 0 + t) :: smallD) arrsD = 35596 :=
  ⟨by norm_num, fun _ _ => rfl⟩

/-- ⚠★★★★ **AND THE LITERAL MUST BE THE ARRAY'S VALUE, NOT ANY LITERAL.**  Swapping to `lit 0` —
    the value an UNBOUND `Pm1` would give (`Gidney2025Direct.lean:756-758`, the historical defect) —
    keeps `hi` true and kills `hmm`, and at modulus `0` the step is the identity
    (`Loop2CircuitBridge.loop2Step_at_zero_modulus_is_the_identity`).

    ⇒ So `hmm : 0 < mm` is what stops the repair from being satisfiable by a degenerate literal, and
    the two evaluations below are what tie the live literal to the shipped `ArrEnv`. -/
theorem the_literal_is_the_arrays_value :
    (GExpr.idx "Pm1" (GExpr.lit 0)).eval smallD arrsD = 35596
  ∧ (GExpr.idx "Pm1" (GExpr.lit 0)).eval smallD [] = 0
  ∧ ∀ (cl n x : Nat), loop2Step cl 0 x n = x :=
  ⟨rfl, rfl, loop2Step_at_zero_modulus_is_the_identity⟩

/-! ## §11. Verifier gate -/

#verify_clean lit_eval
#verify_clean lit_avoids
#verify_clean lit_arrSyms
#verify_clean loadConstBody_applyNatDefined_at_lit
#verify_clean prepMaskedPBody_applyNatDefined_at_lit
#verify_clean step_post_agrees_at_binder_lit
#verify_clean bandInv_step_from_circuit_lit
#verify_clean bandInv_step_full_lit
#verify_clean bandInvB_step_lit
#verify_clean expand_gLoop2_at_lit
#verify_clean denote_gLoop2_fold_at_lit
#verify_clean gLoop2_band_invariant_closed_lit
#verify_clean gLoop2_least_residue_closed_lit
#verify_clean gLoop2_shipped_call_denote_eq_lit
#verify_clean gLoop2_least_residue_at_shipped_args_lit
#verify_clean gLoop2_least_residue_at_smallD
#verify_clean bandWitness_satisfies
#verify_clean hypotheses_jointly_satisfied_at_smallD
#verify_clean gLoop2_least_residue_at_smallD_unconditional
#verify_clean var_waypoint_has_no_instance_at_smallD
#verify_clean lit_waypoint_has_the_instance_at_smallD
#verify_clean the_literal_is_the_arrays_value

end FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2LitCallSite
