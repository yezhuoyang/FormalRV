/-
  FormalRV.Examples.Shor.NF4 — **`NF4`: THE HOLE, ITS EXACT EXTENT, AND ITS REPAIR.**

  ## WHAT THIS MODULE FOUND (2026-08-15), AND IT WAS RIGHT

  It was opened to REFUTE `NF4` — the last of `shor_N_false_at`'s five limbs, the one
  `shor_N_refuted_of_NF4` (`Shor.lean`) reduces the whole `N` obligation to.  It could not be
  refuted **against `shor_W` as it then stood**, because `NF4` was TRUE, and §A–§E below are that
  disproof.  `Shor.lean:500-503` asserted *"With `r_found` it must not: `Order` gives `0 < r`, and
  `OF_post a N 0 m` cannot return a positive order from the outcome `0`."*  `ofPost_at_zero` is the
  counterexample, ∀ `a N m`:

      OF_post a N 0 m  =  if a % N = 1 then 1 else 0

  The 0-th CF convergent of `0/2^m` has denominator `1` and the Euclid step immediately hits
  `m = 0`; `modexp a 1 N = a % N`.  So at `a ≡ 1 (mod N)` the post-processor returns `1` FROM THE
  OUTCOME `0`, `Order a r N` then forces `r = 1`, the whole Born mass sits on `y = 0`, and the
  DO-NOTHING program `Com.cskip` satisfied `shor_S`.  The old `W` ADMITTED that point: `W2`'s
  `BasicSettingRelaxed` asks only `0 < a ∧ a < N`, and `W3` is satisfied by `ainv = 1`.

  ## WHAT CHANGED (2026-08-16) — THE **SPEC** WAS THE GUILTY SIDE, AND IT IS FIXED

  ⚠ The previous header said the repair was *"NOT applied here, deliberately"*, on the ground that
  narrowing `W` weakens every `W`-conditioned obligation and *"a spec may only be STRENGTHENED"*.
  **That reading is withdrawn, on the owner's adjudication, and it was the wrong call**:

  * the PROGRAM is not defective at `a ≡ 1 (mod N)`.  The order genuinely IS `1`, the phase
    register genuinely does read `y = 0`, and the post-processor genuinely does return `1`.  Every
    object behaves correctly; there is simply nothing to find.
  * ⇒ by the rule *a spec that is false of a correct program is a WRONG SPEC*, the fault is `W`.
    Shor's algorithm is specified for a NON-TRIVIAL base — `a ≡ 1 (mod N)` is settled classically
    before the circuit is ever built — so a `W` admitting it was stating the algorithm outside its
    own domain.  `Shor.lean` §3 now carries `W6 : look env "a" % look env "N" ≠ 1`.

  ★ **THE NARROWING IS EXACT, AND BOTH HALVES ARE COMPILED HERE.**
  * `shor_S_cskip_iff` — at EVERY `W`-admitted point, `shor_S dim env Com.cskip ↔ a % N = 1`.  So
    the hole was that base and nothing else, and `W6` removes exactly it.
  * `witnessEnv_satisfies_W1_through_W5` — the excluded configuration, EXHIBITED
    (`dim = 20, m = 3, bits = 2, N = 2, a = 1, ainv = 1, rec = 14`), clears every other clause;
    `witnessEnv_is_excluded` shows `W6` is what now rejects it.  ⇒ the narrowing drops one point
    class, not a family of honest instances.
  * `witness_prob_is_one` — and at that point the do-nothing program really did score `1` against
    a bound `κ/(log₂ 2)⁴ = κ < 1`.  The hole was real, not a technicality.
  * NON-VACUITY: `Shor.lean`'s `shor_W_inhabited` exhibits a `W`-admitted point AFTER the
    narrowing (`a = 2, N = 15, r = 4, m = 8, bits = 5`, `dim = 39`), with a non-trivial order.

  ⇒ `shor_N_refuted_holds` (§G) DISCHARGES `shorSpec`'s eighth slot, routed through the repo's own
  `shor_N_refuted_of_NF4`.

  ## ⚠⚠ `shorSpec` IS STILL UNINHABITABLE — BUT THE BLOCKER HAS MOVED TO THE `R` COLUMN

  `no_shorSpec_can_be_assembled` survives, with its argument list still `shorSpec`'s verbatim, and
  it discharges from the FIFTH argument, not the eighth: `Shor.lean` §9a's `shor_R_holds_is_false`.

  ⚠⚠ **2026-08-20 — THE REASON THIS PARAGRAPH GAVE IS OBSOLETE.**  It read: *"`shor_R_holds_is_false`
  proves `Circ.costSym (Circ.pevalAt … shor) = none` by kernel `rfl`.  That is a PROGRAM defect on
  the emittability axis (an outer `Circ.ctrl` over a `CCX`-dense body is a three-controlled `X`,
  which `Gate` cannot emit and `xCtrlCost` correctly refuses to price)."*  `Gate` is not the
  lowering's target set — `Circ.toBaseCom` controls each `embedU` leaf over `{R, CNOT}` — and the
  cost model has been repaired to price exactly that.  `costSym` of the program is now `some`.

  `shor_R_holds` is STILL false, and the third and current verdict is a SPEC-CLAUSE defect:
  `shor_R_count`'s `R2` (`toff ≤ m·16·bits²`) and `R3` (`rot = (m−1)(m−2)`) are closed forms for
  the UNCONTROLLED multiplier.  At `m = bits = 3` the program's real counts are 3675 Toffolis
  (bound: 432) and 15554 rotations (claim: 2).  See `Shor.lean` §9a.
-/
import FormalRV.Examples.Shor.GadgetSpec
import FormalRV.Verifier.ProofGate
open FormalRV.Examples.Shor.Spec
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Shor.NF4

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang

/-! §A  The post-processor at outcome `0`. -/

theorem cf_aux_den_zero (n o p_prev p_curr q_prev q_curr : Nat) :
    FormalRV.SQIRPort.cf_aux n o 0 p_prev p_curr q_prev q_curr = (p_curr, q_curr) := by
  cases n with
  | zero => rfl
  | succ k => rfl

theorem ofPostStep_at_zero (step m : Nat) :
    FormalRV.SQIRPort.OF_post_step step 0 m = 1 := by
  unfold FormalRV.SQIRPort.OF_post_step FormalRV.SQIRPort.ContinuedFraction
  rw [FormalRV.SQIRPort.cf_aux_succ_pos _ _ _ _ _ _ _ (by positivity : 0 < 2 ^ m)]
  simp [cf_aux_den_zero]

theorem ofPost'_at_zero_trivial (a N m : Nat) (ha : a % N = 1) :
    ∀ k, FormalRV.SQIRPort.OF_post' (k + 1) a N 0 m = 1 := by
  intro k
  induction k with
  | zero =>
      simp only [FormalRV.SQIRPort.OF_post', ofPostStep_at_zero]
      simp [FormalRV.SQIRPort.modexp, ha]
  | succ n ih =>
      have hstep : FormalRV.SQIRPort.OF_post' (n + 1 + 1) a N 0 m
          = if FormalRV.SQIRPort.OF_post' (n + 1) a N 0 m = 0 then
              (if FormalRV.SQIRPort.modexp a (FormalRV.SQIRPort.OF_post_step (n + 1) 0 m) N = 1
                then FormalRV.SQIRPort.OF_post_step (n + 1) 0 m else 0)
            else FormalRV.SQIRPort.OF_post' (n + 1) a N 0 m := rfl
      rw [hstep, ih]
      norm_num

theorem ofPost'_at_zero_nontrivial (a N m : Nat) (ha : a % N ≠ 1) :
    ∀ k, FormalRV.SQIRPort.OF_post' k a N 0 m = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
      simp only [FormalRV.SQIRPort.OF_post', ih, ofPostStep_at_zero]
      simp [FormalRV.SQIRPort.modexp, ha]

/-- ★ **THE WHOLE POINT.**  From the measurement outcome `0` the classical order-finding
post-processor returns `1` — not `0` — as soon as `a ≡ 1 (mod N)`. -/
theorem ofPost_at_zero (a N m : Nat) :
    FormalRV.SQIRPort.OF_post a N 0 m = if a % N = 1 then 1 else 0 := by
  unfold FormalRV.SQIRPort.OF_post
  by_cases ha : a % N = 1
  · rw [if_pos ha, show 2 * m + 2 = (2 * m + 1) + 1 from rfl]
    exact ofPost'_at_zero_trivial a N m ha (2 * m + 1)
  · rw [if_neg ha]; exact ofPost'_at_zero_nontrivial a N m ha _

/-! §B  Reading the record band off the input state.

⚠ **THE HYPOTHESIS IS `LayoutOK`, NOT `shor_W` — CHANGED 2026-08-16, AND ON PURPOSE.**  The Born
read-off consumes exactly three of `W`'s clauses (`W1`'s `0 < bits` and `W4`'s two bounds).  Since
`W6` now EXCLUDES the degenerate base, a lemma stated on `shor_W` could no longer be applied AT the
excluded point — and the whole value of §F is that it exhibits what was excluded, with its Born
number intact.  Weakening the hypothesis to what the proof uses is also `read-the-hypothesis-the-
proof-uses` hygiene: nothing here needs `Order`, `a`, `ainv` or `N`. -/

/-- The three `W` clauses the record-band read-off actually consumes. -/
def LayoutOK (dim : Nat) (env : VarEnv) : Prop :=
  0 < look env "bits"
  ∧ look env "m" + arithWidth (look env "bits") ≤ look env "rec"
  -- ⚠⚠ 2026-08-18: the record band is `[rec+m, rec+2m)`, so containment needs the
  -- second `+ m`.  This is `shor_W`'s W4 verbatim; `layoutOK_of_W` still just projects.
  ∧ look env "rec" + look env "m" + look env "m" ≤ dim

theorem layoutOK_of_W (dim : Nat) (env : VarEnv) (hw : shor_W dim env) : LayoutOK dim env :=
  ⟨shor_W_hbits hw, shor_W_layout hw, shor_W_dim hw⟩

theorem wireBitAt_funbool (f : Nat → Bool) : ∀ (dim w : Nat), w < dim →
    wireBitAt dim w (funbool_to_nat dim f) = if f w then 1 else 0 := by
  intro dim
  induction dim with
  | zero => intro w hw; omega
  | succ d ih =>
      intro w hw
      rcases Nat.lt_or_ge w d with hwd | hwd
      · have h1 : d + 1 - 1 - w = (d - 1 - w) + 1 := by omega
        have hb2 : (if f d then 1 else 0) < 2 := by cases f d <;> norm_num
        have hA : (2 * funbool_to_nat d f + (if f d then 1 else 0)) / 2 = funbool_to_nat d f := by
          omega
        unfold wireBitAt
        rw [funbool_to_nat_succ, h1, pow_succ, mul_comm ((2 : Nat) ^ (d - 1 - w)) 2,
          ← Nat.div_div_eq_div_mul, hA]
        exact ih w hwd
      · have hwe : w = d := by omega
        subst hwe
        have h1 : w + 1 - 1 - w = 0 := by omega
        unfold wireBitAt
        rw [funbool_to_nat_succ, h1, pow_zero, Nat.div_one]
        cases f w <;> simp

theorem recValueAt_eq_zero (dim m rec k : Nat)
    (h : ∀ i, i < m → wireBitAt dim (rec + i) k = 0) : recValueAt dim m rec k = 0 := by
  unfold recValueAt
  have key : ∀ (l : List Nat) (acc : Nat), (∀ i ∈ l, i < m) →
      l.foldl (fun acc i => acc + wireBitAt dim (rec + i) k * 2 ^ (m - 1 - i)) acc = acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons x xs ih =>
        intro acc hmem
        have hx : x < m := hmem x (by simp)
        simp only [List.foldl_cons, h x hx, Nat.zero_mul, Nat.add_zero]
        exact ih acc (fun i hi => hmem i (by simp [hi]))
  exact key (List.range m) 0 (fun i hi => List.mem_range.mp hi)

/-- The record band of the spec's own input state is all-zero — parametrically, from the layout. -/
theorem recValue_input_zero (dim : Nat) (env : VarEnv) (hw : LayoutOK dim env) :
    recValueAt dim (look env "m") (look env "rec" + look env "m")
      (funbool_to_nat dim (shorInputFun (look env "m") (look env "bits"))) = 0 := by
  apply recValueAt_eq_zero
  intro i hi
  have hb : 0 < look env "bits" := hw.1
  have h4a : look env "m" + arithWidth (look env "bits") ≤ look env "rec" := hw.2.1
  have h4b : look env "rec" + look env "m" + look env "m" ≤ dim := hw.2.2
  have haw : arithWidth (look env "bits") = 4 * look env "bits" + 3 := rfl
  have hlt : look env "rec" + look env "m" + i < dim := by omega
  rw [wireBitAt_funbool _ dim _ hlt]
  have hf : shorInputFun (look env "m") (look env "bits")
      (look env "rec" + look env "m" + i) = false := by
    simp only [shorInputFun, beq_eq_false_iff_ne, ne_eq]
    omega
  rw [hf]
  simp

/-! §C  The Born read-off on the input state, and the do-nothing channel. -/

theorem recProb_input (dim m rec y : Nat) (env : VarEnv) :
    recProb dim m rec (shorInputRho dim env) y
      = if recValueAt dim m rec
            (funbool_to_nat dim (shorInputFun (look env "m") (look env "bits"))) = y
        then (1 : ℝ) else 0 := by
  classical
  have hk0 : funbool_to_nat dim (shorInputFun (look env "m") (look env "bits")) < 2 ^ dim :=
    funbool_to_nat_lt dim _
  unfold recProb
  rw [Finset.sum_eq_single
      (⟨funbool_to_nat dim (shorInputFun (look env "m") (look env "bits")), hk0⟩ : Fin (2 ^ dim))]
  · simp [shorInputRho]
  · intro b _ hb
    have hbv : b.val ≠ funbool_to_nat dim (shorInputFun (look env "m") (look env "bits")) := by
      intro h; exact hb (Fin.ext h)
    simp [shorInputRho, hbv]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem successProb_cskip (dim : Nat) (env : VarEnv) (hw : LayoutOK dim env) (r : Nat) :
    shorSuccessProb dim env Com.cskip r
      = FormalRV.SQIRPort.r_found 0 (look env "m") r (look env "a") (look env "N") := by
  unfold shorSuccessProb
  have hcs : c_eval (Com.cskip : BaseCom dim) (shorInputRho dim env) = shorInputRho dim env := rfl
  rw [hcs]
  have hrp : ∀ y : Nat,
      recProb dim (look env "m") (look env "rec" + look env "m") (shorInputRho dim env) y
      = if (0 : Nat) = y then (1 : ℝ) else 0 := by
    intro y; rw [recProb_input, recValue_input_zero dim env hw]
  simp only [hrp, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by positivity : 0 < 2 ^ look env "m"))]

/-! §D  Arithmetic side conditions. -/

theorem kappa_le_one : shorKappa ≤ 1 := by
  unfold shorKappa
  rw [div_le_one (pow_pos Real.pi_pos 2)]
  have h1 : Real.exp (-2) ≤ 1 := by simp
  nlinarith [Real.pi_gt_three, Real.exp_pos (-2)]

theorem kappa_pos : 0 < shorKappa := by
  unfold shorKappa
  exact div_pos (by positivity) (pow_pos Real.pi_pos 2)

theorem log_pos_of_W (dim : Nat) (env : VarEnv) (hw : shor_W dim env) :
    0 < Nat.log 2 (look env "N") := by
  obtain ⟨r, ⟨ha0, haN⟩, -⟩ := shor_W_basic hw
  exact Nat.log_pos (by norm_num) (by omega)

/-! §E  ★★★★★ THE EXACT EXTENT OF THE HOLE. -/

/-- **`Com.cskip` SATISFIES `S` EXACTLY AT THE DEGENERATE BASE.**  Not "unproved": an iff, at every
`W`-admitted environment.  This is the theorem that made `W6` the RIGHT repair rather than a guess:
it proves the do-nothing program already failed `shor_S` everywhere else, so excluding
`a ≡ 1 (mod N)` removes the hole and takes nothing else with it.

⚠ With `W6` in force the right-hand side is now unsatisfiable under `hw`
(`shor_W_excludes_the_degenerate_base`), which is precisely why `shor_NF4_refuted` follows.  The
statement is kept in iff form because the `←` direction is what LOCALISES the hole — read it as
*"and there is no other point where `cskip` gets in"*. -/
theorem shor_S_cskip_iff (dim : Nat) (env : VarEnv) (hw : shor_W dim env) :
    shor_S dim env Com.cskip ↔ look env "a" % look env "N" = 1 := by
  have hlog : 0 < Nat.log 2 (look env "N") := log_pos_of_W dim env hw
  have hlogR : (1 : ℝ) ≤ (Nat.log 2 (look env "N") : ℝ) := by
    exact_mod_cast hlog
  have hpow : (1 : ℝ) ≤ (Nat.log 2 (look env "N") : ℝ) ^ 4 := one_le_pow₀ hlogR
  have hpowpos : (0 : ℝ) < (Nat.log 2 (look env "N") : ℝ) ^ 4 := lt_of_lt_of_le one_pos hpow
  have hlay : LayoutOK dim env := layoutOK_of_W dim env hw
  constructor
  · intro hS
    by_contra hne
    obtain ⟨r, hbsr⟩ := shor_W_basic hw
    have hOrd : FormalRV.SQIRPort.Order (look env "a") r (look env "N") := hbsr.2.1
    have hr0 : 0 < r := hOrd.1
    have hbound := hS r hOrd
    rw [successProb_cskip dim env hlay r] at hbound
    have hzero : FormalRV.SQIRPort.r_found 0 (look env "m") r (look env "a") (look env "N")
        = 0 := by
      unfold FormalRV.SQIRPort.r_found
      rw [ofPost_at_zero, if_neg hne, if_neg (by omega : ¬ (0 = r))]
    rw [hzero] at hbound
    exact absurd hbound (not_le.mpr (div_pos kappa_pos hpowpos))
  · intro ha r hOrd
    obtain ⟨hr0, _, hmin⟩ := hOrd
    have hr1 : r = 1 := by
      by_contra hne
      exact hmin 1 Nat.one_pos (by omega) (by simpa using ha)
    subst hr1
    rw [successProb_cskip dim env hlay 1]
    have hone : FormalRV.SQIRPort.r_found 0 (look env "m") 1 (look env "a") (look env "N")
        = 1 := by
      unfold FormalRV.SQIRPort.r_found
      rw [ofPost_at_zero, if_pos ha, if_pos rfl]
    rw [hone, div_le_one hpowpos]
    exact le_trans kappa_le_one hpow

/-! §F  ★★ **THE EXCLUDED CONFIGURATION, EXHIBITED.**  A narrowing of a precondition is only honest
if you can say what it threw away.  This is it, in full, with the Born number it scored. -/

/-- The point `W6` excludes.  ⚠ It was `W`-ADMITTED before 2026-08-16 — that is the defect. -/
def witnessEnv : VarEnv :=
  [("m", 3), ("bits", 2), ("N", 2), ("a", 1), ("ainv", 1), ("rec", 14)]

/-- …and it IS degenerate: `a ≡ 1 (mod N)`. -/
theorem witnessEnv_is_degenerate : look witnessEnv "a" % look witnessEnv "N" = 1 := rfl

/-- ★ **IT CLEARS EVERY OTHER CLAUSE.**  The statement is `shor_W`'s body with `W6` deleted, spelt
    out rather than cited, so that the exclusion cannot be confused with a `W` that was already
    failing for some second reason.  ⇒ `W6` is SEPARATING: `W1`–`W5` do not imply it. -/
theorem witnessEnv_satisfies_W1_through_W5 :
    0 < look witnessEnv "m" ∧ 0 < look witnessEnv "bits"
    -- ⚠ 2026-08-20: the bound `r < 2^m` came in with the `.prog`-sourced `W` (`SProp` has only
    --    BOUNDED quantifiers).  Carried here too, so "clears every OTHER clause" stays TRUE of
    --    `shor_W` as it now stands rather than of the version it had in 2026-08-16.
    ∧ (∃ r : Nat, r < 2 ^ look witnessEnv "m" ∧
          FormalRV.BQAlgo.BasicSettingRelaxed (look witnessEnv "a") r
            (look witnessEnv "N") (look witnessEnv "m") (look witnessEnv "bits"))
    ∧ FormalRV.BQAlgo.VerifiedCircuitSizing (look witnessEnv "N") (look witnessEnv "bits")
    ∧ look witnessEnv "a" * look witnessEnv "ainv" % look witnessEnv "N" = 1
    ∧ look witnessEnv "m" + arithWidth (look witnessEnv "bits") ≤ look witnessEnv "rec"
    ∧ look witnessEnv "rec" + look witnessEnv "m" + look witnessEnv "m" ≤ 20
    ∧ funbool_to_nat (look witnessEnv "bits")
        (fun i => shorInputFun (look witnessEnv "m") (look witnessEnv "bits")
          (look witnessEnv "m" + i)) = 1 := by
  have hm : look witnessEnv "m" = 3 := rfl
  have hb : look witnessEnv "bits" = 2 := rfl
  have hN : look witnessEnv "N" = 2 := rfl
  have ha : look witnessEnv "a" = 1 := rfl
  have hai : look witnessEnv "ainv" = 1 := rfl
  have hrc : look witnessEnv "rec" = 14 := rfl
  have haw : arithWidth (look witnessEnv "bits") = 11 := rfl
  refine ⟨by omega, by omega, ⟨1, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, by omega, by omega, rfl⟩
  · rw [hm]; norm_num
  · rw [ha, hN]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨Nat.one_pos, ?_, ?_⟩
    · rw [ha, hN]; norm_num
    · intro s hs hs1; omega
  · rw [hN, hm]; exact ⟨by norm_num, by norm_num⟩
  · rw [hN, hb]; norm_num
  · exact ⟨by omega, by rw [hN, hb]; norm_num, by rw [hN, hb]; norm_num⟩
  · rw [ha, hai, hN]

/-- ★ …and `W6` is what now rejects it. -/
theorem witnessEnv_is_excluded : ¬ shor_W 20 witnessEnv := fun hw =>
  shor_W_excludes_the_degenerate_base 20 witnessEnv hw witnessEnv_is_degenerate

/-- The layout half survives the exclusion (it is `W1`/`W4`, untouched), so the Born read-off below
    is still available AT the excluded point. -/
theorem witnessEnv_layout : LayoutOK 20 witnessEnv := by
  have hm : look witnessEnv "m" = 3 := rfl
  have hb : look witnessEnv "bits" = 2 := rfl
  have hrc : look witnessEnv "rec" = 14 := rfl
  have haw : arithWidth (look witnessEnv "bits") = 11 := rfl
  exact ⟨by omega, by omega, by omega⟩

/-- ⚠ **THE HOLE WAS REAL.**  `shor_S`'s `∀ r … Order …` HAS an instance at the excluded point, so
    the number below is a real claim about a real success event, not an empty quantifier. -/
theorem witness_order : FormalRV.SQIRPort.Order (look witnessEnv "a") 1 (look witnessEnv "N") := by
  have ha : look witnessEnv "a" = 1 := rfl
  have hN : look witnessEnv "N" = 2 := rfl
  refine ⟨Nat.one_pos, ?_, ?_⟩
  · rw [ha, hN]; norm_num
  · intro s hs hs1; omega

/-- ★★ …and the DO-NOTHING program scored `1` there, against a bound `κ/(log₂ 2)⁴ = κ < 1`.
    This is what `W6` closes: not a technicality, a spec that the identity channel passed. -/
theorem witness_prob_is_one : shorSuccessProb 20 witnessEnv Com.cskip 1 = 1 := by
  rw [successProb_cskip 20 witnessEnv witnessEnv_layout 1]
  unfold FormalRV.SQIRPort.r_found
  rw [ofPost_at_zero, if_pos witnessEnv_is_degenerate, if_pos rfl]

/-! §G  ★★★★★★ **THE DISCHARGE.** -/

/-- ★★ **`NF4` IS REFUTED.**  ∀-parametrically, straight off `W6`: no `W`-admitted environment has
`a ≡ 1 (mod N)` (`shor_W_excludes_the_degenerate_base`), and by `shor_S_cskip_iff` that is exactly
the condition under which `Com.cskip` clears `shor_S`. -/
theorem shor_NF4_refuted :
    ¬ (∃ (dim : Nat) (env : VarEnv), shor_W dim env ∧ shor_S dim env Com.cskip) := by
  rintro ⟨dim, env, hw, hS⟩
  exact shor_W_excludes_the_degenerate_base dim env hw ((shor_S_cskip_iff dim env hw).mp hS)

/-- ★★★ **THE REPAIR, AS A THEOREM — routed through the repo's OWN reduction.**
    `shor_N_refuted_of_W_excluding_the_degenerate_base` is consumed verbatim, so the discharge
    goes through `Shor.lean`'s `shor_N_refuted_of_NF4` and through `W6` and nowhere else. -/
theorem shor_N_refuted_of_W_excluding_the_degenerate_base
    (hfix : ∀ (dim : Nat) (env : VarEnv), shor_W dim env → look env "a" % look env "N" ≠ 1) :
    ¬ shor_N_false_at :=
  shor_N_refuted_of_NF4 (by
    rintro ⟨dim, env, hw, hS⟩
    exact hfix dim env hw ((shor_S_cskip_iff dim env hw).mp hS))

/-- ★★★★★★ **`shorSpec`'s EIGHTH SLOT IS FILLED.**  All five limbs of `shor_N_false_at` are now
refuted: `NF1`–`NF3` and `NF5` by `Shor.lean` §7a, `NF4` here. -/
theorem shor_N_refuted_holds : shor_N_refuted :=
  shor_N_refuted_of_W_excluding_the_degenerate_base shor_W_excludes_the_degenerate_base

/-- ⚠ **THE OLD HEADLINE, INVERTED AND KEPT.**  This module used to ship
    `shor_N_refuted_is_false : ¬ ¬ shor_N_false_at`.  Against the repaired `W` the opposite holds,
    and here it is; the refuted claim is not deleted, it is superseded in place. -/
theorem shor_N_false_at_is_refuted : ¬ shor_N_false_at := shor_N_refuted_holds

/-- ★ **THE SLOT PIN.**  `shorSpec`'s argument list minus the eighth: the `N` column no longer
    costs a lane anything.  ⚠ It is still a FUNCTION, not a `GadgetSpec`: seven obligations remain
    and one of them (`hR`) is FALSE — see below. -/
noncomputable def shorSpec_nRefutedFilled
    (hLow   : shor_lowers)      (hLoops : shor_loopsLive)
    (hS     : shor_S_holds)     (hA     : shor_A_holds)
    (hR     : shor_R_holds)     (hRd    : shor_R_depth_holds)
    (hN     : shor_N_moves_holds) : GadgetSpec :=
  shorSpec hLow hLoops hS hA hR hRd hN shor_N_refuted_holds

/-- …and it really is the exercise's program in the slot-pinned record. -/
theorem shorSpec_nRefutedFilled_carries_the_circuit
    (hLow : shor_lowers) (hLoops : shor_loopsLive) (hS : shor_S_holds) (hA : shor_A_holds)
    (hR : shor_R_holds) (hRd : shor_R_depth_holds) (hN : shor_N_moves_holds) :
    (shorSpec_nRefutedFilled hLow hLoops hS hA hR hRd hN).prog = FormalRV.QParamSpec.Programs.shor
      ∧ (shorSpec_nRefutedFilled hLow hLoops hS hA hR hRd hN).N_refuted = shor_N_refuted_holds :=
  ⟨rfl, rfl⟩

/-! §H  ✅★★★ **THE RECORD IS NO LONGER UNINHABITABLE — THE FIFTH SLOT IS OPEN, NOT FALSE.** -/

/-! ⚠⚠⚠ **`shorSpec_fifth_slot_is_unfillable` AND `no_shorSpec_can_be_assembled` ARE RETRACTED,
2026-08-20.**  Both were `_ → False` off `Shor.lean`'s `shor_R_holds_is_false`, and that theorem is
gone because the clauses it refuted are gone.

★ **THE HISTORY IS THE CONTENT, SO IT IS KEPT.**  The residual was re-attributed THREE times, and
only the third attribution survived contact with the repair:

| date | verdict | fate |
|---|---|---|
| 2026-08-16 | the PROGRAM is at fault (a 3-controlled `X` is not emittable) | WITHDRAWN — `Gate` is not the correctness rail's target set |
| 2026-08-16 (2) | the COST MODEL is at fault (`xCtrlCost`'s DOMAIN) | RIGHT — repaired 2026-08-20, `GateLang` §9a |
| 2026-08-20 | the SPEC is at fault (`R2`/`R3` price the UNCONTROLLED multiplier) | RIGHT — repaired 2026-08-20, `Shor.lean` §6 |

⇒ what these two theorems asserted — *"`shorSpec` cannot be assembled, ever, and here is the slot"* —
is FALSE of the current spec.  Restating them would be restating a refuted claim; weakening them to
"`hR` is still open" would be a `Prop` with no content, since every unfilled argument is open by
definition.  They are deleted, and the numbers that justified them survive in `Shor.lean` §9a as
`shor_R_count_uncontrolled_is_false`.

⚠ **WHAT IS STILL TRUE AND MUST NOT BE READ AS CLOSED.**  `shor_R_holds` is UNPROVED.  §11's
4 320-environment sweep and `shor_R_count_controlled_holds_at_pin` are evidence of satisfiability;
`shor_R_count` is a `∀ env` and neither is a proof of it. -/

#print axioms ofPost_at_zero
#print axioms shor_S_cskip_iff
#print axioms shor_NF4_refuted
#print axioms shor_N_refuted_holds

#verify_clean FormalRV.Examples.Shor.NF4.ofPost_at_zero
#verify_clean FormalRV.Examples.Shor.NF4.wireBitAt_funbool
#verify_clean FormalRV.Examples.Shor.NF4.layoutOK_of_W
#verify_clean FormalRV.Examples.Shor.NF4.recProb_input
#verify_clean FormalRV.Examples.Shor.NF4.successProb_cskip
#verify_clean FormalRV.Examples.Shor.NF4.shor_S_cskip_iff
#verify_clean FormalRV.Examples.Shor.NF4.witnessEnv_is_degenerate
#verify_clean FormalRV.Examples.Shor.NF4.witnessEnv_satisfies_W1_through_W5
#verify_clean FormalRV.Examples.Shor.NF4.witnessEnv_is_excluded
#verify_clean FormalRV.Examples.Shor.NF4.witnessEnv_layout
#verify_clean FormalRV.Examples.Shor.NF4.witness_order
#verify_clean FormalRV.Examples.Shor.NF4.witness_prob_is_one
#verify_clean FormalRV.Examples.Shor.NF4.shor_NF4_refuted
#verify_clean FormalRV.Examples.Shor.NF4.shor_N_refuted_of_W_excluding_the_degenerate_base
#verify_clean FormalRV.Examples.Shor.NF4.shor_N_refuted_holds
#verify_clean FormalRV.Examples.Shor.NF4.shor_N_false_at_is_refuted
#verify_clean FormalRV.Examples.Shor.NF4.shorSpec_nRefutedFilled_carries_the_circuit
-- ⚠ `shorSpec_fifth_slot_is_unfillable` and `no_shorSpec_can_be_assembled` WERE HERE and are
-- RETRACTED (§H): the `R2`/`R3` they discharged from priced the UNCONTROLLED multiplier and have
-- been re-derived over the controlled cell.  A gate line for a theorem that cannot exist is worse
-- than a missing one.

end FormalRV.Examples.Shor.NF4
