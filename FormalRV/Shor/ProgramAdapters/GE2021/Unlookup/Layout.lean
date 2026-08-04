/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Layout
  ───────────────────────────────────────────────────
  OBLIGATION DISCHARGED: the **footprint** (`Contract.LayoutSafe`, via `CircIR.confinedIn`) of
  `powerProduct` and `powerProductRelease`, at EVERY width `k`.  Nothing else — no cost, no
  workspace, no semantics.

  ## Why `confinedIn` and not `confinedTo`

  `confinedTo` states containment in ONE interval.  These gadgets touch TWO disjoint blocks — the
  address register `[addrBase, addrBase + k)` and the power-product block `[ppBase, ppBase + 2^k)` —
  which in the shipped layout are far apart, so the interval form could only assert their convex
  hull.  `confinedIn` takes the set.

  ## ⚠ The `1 ≤ k` hypothesis is REAL, and was found by measurement

  `powerProduct` emits `X ppBase ; CX addrBase (ppBase+1)` BEFORE its loop, unconditionally.  At
  `k = 0` the power-product block is `[ppBase, ppBase+1)`, so `ppBase+1` escapes it, and `addrBase`
  is touched while the address block is empty.  Measured: the containment holds at every `k ≥ 1`
  and FAILS at `k = 0`.  So the hypothesis is not defensive noise — it is the gadget's actual
  domain, and `k = 0` (a zero-bit address half) is meaningless anyway.

  The release has no such edge case: it touches nothing at `k = 0`.

  ## Separation

  ONE obligation.  Imports the program, the syntactic layout algebra, and the proof gate — no
  `*.Cost`, no `*.Functional`, no `*.Workspace`, and not `Contract.Instances.CircIR` (the
  semantics).  `check_layering` R10/R11 fails the build if that changes.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Bodies
import FormalRV.Contract.Instances.CircSyntax
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupLayout

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies

set_option autoImplicit false

/-! ## §1. The footprint set -/

/-- The two blocks the power-product gadgets are allowed to touch. -/
def ppSet (addrBase ppBase k : Nat) : Unit → Nat → Prop := fun _ w =>
  (∃ j, j < k ∧ w = addrBase + j) ∨ (∃ m, m < 2 ^ k ∧ w = ppBase + m)

/-- Reading a variable past an unrelated binding. -/
theorem eval_cons (s t : String) (v : Nat) (env : VarEnv) (aenv : ArrEnv)
    (h : (t == s) = false) :
    (GExpr.var s).eval ((t, v) :: env) aenv = (GExpr.var s).eval env aenv := by
  simp [GExpr.eval, List.find?, h]

/-! The three arithmetic facts, proved inline: this tier's import list is deliberately thin, so
`ring` is unavailable and the Mathlib spellings vary by version. -/

private theorem two_pow_pos : ∀ m : Nat, 0 < 2 ^ m := by
  intro m
  induction m with
  | zero => decide
  | succ j ih => have hp : (2 : Nat) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j; omega

private theorem two_pow_mono : ∀ {i k : Nat}, i ≤ k → 2 ^ i ≤ 2 ^ k := by
  intro i k h
  induction k with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
      rcases Nat.lt_or_ge i (n + 1) with hh | hh
      · have hle := ih (by omega)
        have hp : (2 : Nat) ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        have := two_pow_pos n
        omega
      · have : i = n + 1 := by omega
        subst this; exact Nat.le_refl _

/-- `2 ^ i < 2 ^ k` when `i < k`. -/
private theorem pow_lt_pow_of_lt {i k : Nat} (h : i < k) : 2 ^ i < 2 ^ k := by
  have h1 : (2 : Nat) ^ (i + 1) ≤ 2 ^ k := two_pow_mono h
  have hp : (2 : Nat) ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
  have := two_pow_pos i
  omega

/-- `2 ^ i + 2 ^ i ≤ 2 ^ k` when `i < k`. -/
private theorem pow_succ_le {i k : Nat} (h : i < k) : 2 ^ i + 2 ^ i ≤ 2 ^ k := by
  have h1 : (2 : Nat) ^ (i + 1) ≤ 2 ^ k := two_pow_mono h
  have hp : (2 : Nat) ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
  omega

/-! ## §2. `powerProduct`'s footprint, at every `k ≥ 1`

The side goals are discharged by the `CircSyntax` normalisation set, which flattens `.add`/`.pow`/
`.lit` and walks `.var` past the loop's own binding while leaving the variable read FOLDED — so the
hypotheses `hk`/`ha`/`hp`, stated in that same folded form, match and `omega` closes. -/

/-- The normalisation set: structure only, variables left folded. -/
private theorem ppBody_confinedIn_aux : True := trivial

/-- **★ The power-product compute touches only the address block and its own block.** -/
theorem ppBody_confinedIn (env : VarEnv) (aenv : ArrEnv) (k addrBase ppBase : Nat)
    (hk : (GExpr.var "k").eval env aenv = k)
    (ha : (GExpr.var "addrBase").eval env aenv = addrBase)
    (hp : (GExpr.var "ppBase").eval env aenv = ppBase)
    (hk1 : 1 ≤ k) :
    confinedIn env aenv (ppSet addrBase ppBase k) ()
      (ppBody (.var "k") (.var "addrBase") (.var "ppBase")) := by
  have h2k : 1 < 2 ^ k := by
    have := pow_lt_pow_of_lt (show 0 < k by omega); simpa using this
  refine confinedIn_seq env aenv _ () _ _ ?_ (confinedIn_seq env aenv _ () _ _ ?_ ?_)
  · exact confinedIn_X env aenv _ () _ (Or.inr ⟨0, by omega, by omega⟩)
  · refine confinedIn_CX env aenv _ () _ _ (Or.inl ⟨0, by omega, by omega⟩)
      (Or.inr ⟨1, by omega, ?_⟩)
    simp only [eval_add, eval_lit]
    try omega
  · refine confinedIn_forRange env aenv _ () "i" (.lit 1) (.var "k") _ ?_
    intro j hj
    simp only [eval_lit, hk] at hj
    have hkj : 1 + j < k := by omega
    have ha' : (GExpr.var "addrBase").eval (("i", 1 + j) :: env) aenv
        = addrBase := by rw [eval_var_skip _ _ _ _ _ (by decide)]; exact ha
    have hp' : (GExpr.var "ppBase").eval (("i", 1 + j) :: env) aenv
        = ppBase := by rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hp
    have hi' : (GExpr.var "i").eval (("i", 1 + j) :: env) aenv = 1 + j := by
      rw [eval_var_here]
    refine confinedIn_seq _ aenv _ () _ _ ?_ ?_
    · refine confinedIn_CX _ aenv _ () _ _ (Or.inl ⟨1 + j, hkj, ?_⟩)
        (Or.inr ⟨2 ^ (1 + j), pow_lt_pow_of_lt hkj, ?_⟩)
      · simp only [eval_lit, eval_add, ha', hi']
        try omega
      · simp only [eval_lit, eval_add, eval_pow, hp', hi']
        try omega
    · refine confinedIn_forRange _ aenv _ () "S" (.lit 1) (.pow (.lit 2) (.var "i")) _ ?_
      intro m hm
      simp only [eval_pow, eval_lit, hi'] at hm
      have ha2 : (GExpr.var "addrBase").eval
          (("S", 1 + m) :: ("i", 1 + j) :: env)
            aenv = addrBase := by rw [eval_var_skip _ _ _ _ _ (by decide)]; exact ha'
      have hp2 : (GExpr.var "ppBase").eval
          (("S", 1 + m) :: ("i", 1 + j) :: env)
            aenv = ppBase := by rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hp'
      have hi2 : (GExpr.var "i").eval
          (("S", 1 + m) :: ("i", 1 + j) :: env)
            aenv = 1 + j := by rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hi'
      have hS2 : (GExpr.var "S").eval
          (("S", 1 + m) :: ("i", 1 + j) :: env)
            aenv = 1 + m := by rw [eval_var_here]
      have hsum := pow_succ_le hkj
      refine confinedIn_CCX _ aenv _ () _ _ _
        (Or.inr ⟨1 + m, Nat.lt_trans (by omega) (pow_lt_pow_of_lt hkj), ?_⟩)
        (Or.inl ⟨1 + j, hkj, ?_⟩)
        (Or.inr ⟨1 + m + 2 ^ (1 + j), by omega, ?_⟩)
      · simp only [eval_lit, eval_add, hp2, hS2]
        try omega
      · simp only [eval_lit, eval_add, ha2, hi2]
        try omega
      · simp only [eval_lit, eval_add, eval_pow, hp2, hS2, hi2]
        try omega

/-! ## §3. The RELEASE's footprint, at every `k` — including `k = 0`

Same set.  Unlike the compute, the release needs NO `1 ≤ k` hypothesis: at `k = 0` both its loops
are empty and it touches only `ppBase`, which is in the block (`0 < 2^0`).  That asymmetry is real
and was measured before either proof was written.

The `cif`/`ctrl` rules earn their keep here: the body is a `forRange` of `cif`s over
`Circ.CZ = .ctrl _ (.Rz _ 0)`, and `confinedTo` had no rule for either constructor. -/

/-- **★ The measurement-based uncompute stays inside the same two blocks, at every `k`.** -/
theorem relBody_confinedIn (env : VarEnv) (aenv : ArrEnv) (k addrBase ppBase : Nat)
    (hk : (GExpr.var "k").eval env aenv = k)
    (ha : (GExpr.var "addrBase").eval env aenv = addrBase)
    (hp : (GExpr.var "ppBase").eval env aenv = ppBase) :
    confinedIn env aenv (ppSet addrBase ppBase k) ()
      (relBody (.var "k") (.var "addrBase") (.var "ppBase")) := by
  have h2k : 0 < 2 ^ k := two_pow_pos k
  refine confinedIn_seq env aenv _ () _ _ ?_ (confinedIn_seq env aenv _ () _ _ ?_ ?_)
  · -- the measured release, outer loop DOWN over i < k
    refine confinedIn_forRangeDown env aenv _ () "i" (.var "k") _ ?_
    intro i hi
    simp only [hk] at hi
    have ha' : (GExpr.var "addrBase").eval (("i", i) :: env) aenv = addrBase := by
      rw [eval_var_skip _ _ _ _ _ (by decide)]; exact ha
    have hp' : (GExpr.var "ppBase").eval (("i", i) :: env) aenv = ppBase := by
      rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hp
    have hi' : (GExpr.var "i").eval (("i", i) :: env) aenv = i := by rw [eval_var_here]
    refine confinedIn_forRange _ aenv _ () "S" (.lit 1) (.pow (.lit 2) (.var "i")) _ ?_
    intro m hm
    simp only [eval_pow, eval_lit, hi'] at hm
    simp only [eval_lit]
    have ha2 : (GExpr.var "addrBase").eval (("S", 1 + m) :: ("i", i) :: env) aenv = addrBase := by
      rw [eval_var_skip _ _ _ _ _ (by decide)]; exact ha'
    have hp2 : (GExpr.var "ppBase").eval (("S", 1 + m) :: ("i", i) :: env) aenv = ppBase := by
      rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hp'
    have hi2 : (GExpr.var "i").eval (("S", 1 + m) :: ("i", i) :: env) aenv = i := by
      rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hi'
    have hS2 : (GExpr.var "S").eval (("S", 1 + m) :: ("i", i) :: env) aenv = 1 + m := by
      rw [eval_var_here]
    have hsum := pow_succ_le hi
    -- the released ancilla `ppBase + S + 2^i`, used by H, measure, the cif guard and the final X
    have hanc : ppSet addrBase ppBase k () (ppBase + (1 + m + 2 ^ i)) :=
      Or.inr ⟨1 + m + 2 ^ i, by omega, by omega⟩
    have hancE : (GExpr.add (.add (.var "ppBase") (.var "S")) (.pow (.lit 2) (.var "i"))).eval
        (("S", 1 + m) :: ("i", i) :: env) aenv = ppBase + (1 + m + 2 ^ i) := by
      simp only [eval_lit, eval_add, eval_pow, hp2, hS2, hi2]; omega
    refine confinedIn_seq _ aenv _ () _ _ ?_ (confinedIn_seq _ aenv _ () _ _ ?_ ?_)
    · exact confinedIn_H _ aenv _ () _ (by rw [hancE]; exact hanc)
    · exact confinedIn_measure _ aenv _ () _ _ (by rw [hancE]; exact hanc) (by rw [hancE]; exact hanc)
    · refine confinedIn_cif _ aenv _ () _ _ (by rw [hancE]; exact hanc) ?_
      refine confinedIn_seq _ aenv _ () _ _ ?_ ?_
      · -- Circ.CZ (ppBase + S) (addrBase + i)  =  .ctrl _ (.Rz _ 0)
        refine confinedIn_ctrl _ aenv _ () _ _ ?_ ?_
        · exact Or.inr ⟨1 + m, by omega, by simp only [eval_lit, eval_add, hp2, hS2]⟩
        · exact confinedIn_Rz _ aenv _ () _ _
            (Or.inl ⟨i, hi, by simp only [eval_lit, eval_add, ha2, hi2]⟩)
      · exact confinedIn_X _ aenv _ () _ (by rw [hancE]; exact hanc)
  · -- the Clifford copies: CX (addrBase + i) (ppBase + 2^i)
    refine confinedIn_forRange env aenv _ () "i" (.lit 0) (.var "k") _ ?_
    intro i hi
    simp only [eval_lit, hk] at hi
    simp only [eval_lit]
    -- the goal's env normalises to `("i", i)` via `Nat.zero_add`; state the haves the same way
    simp only [Nat.zero_add]
    have ha' : (GExpr.var "addrBase").eval (("i", i) :: env) aenv = addrBase := by
      rw [eval_var_skip _ _ _ _ _ (by decide)]; exact ha
    have hp' : (GExpr.var "ppBase").eval (("i", i) :: env) aenv = ppBase := by
      rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hp
    have hi' : (GExpr.var "i").eval (("i", i) :: env) aenv = i := by rw [eval_var_here]
    refine confinedIn_CX _ aenv _ () _ _ (Or.inl ⟨i, by omega, ?_⟩)
      (Or.inr ⟨2 ^ i, pow_lt_pow_of_lt (by omega), ?_⟩)
    · simp only [eval_lit, eval_add, ha', hi', Nat.zero_add]
      try omega
    · simp only [eval_lit, eval_add, eval_pow, hp', hi', Nat.zero_add]
      try omega
  · exact confinedIn_X env aenv _ () _ (Or.inr ⟨0, by omega, by omega⟩)

/-! ## §4. The masked phase flips' footprint

A DIFFERENT set from the power products: the flips touch only the two power-product blocks, never
the address.  So this is its own predicate rather than a reuse of `ppSet` — writing it as `ppSet`
would over-approximate and lose the fact that the address is untouched here.

`confinedIn_ite` earns its keep: the body branches on table data, and BOTH branches must stay in
the set (the `skip` branch trivially). -/

/-- The two power-product blocks. -/
def mpfSet (ppLow ppHigh kL kH : Nat) : Unit → Nat → Prop := fun _ w =>
  (∃ a, a < 2 ^ kL ∧ w = ppLow + a) ∨ (∃ b, b < 2 ^ kH ∧ w = ppHigh + b)

/-- **★ The masked phase flips touch only the two power-product blocks — never the address.** -/
theorem mpfBody_confinedIn (env : VarEnv) (aenv : ArrEnv) (kL kH ppLow ppHigh : Nat)
    (hkL : (GExpr.var "kL").eval env aenv = kL)
    (hkH : (GExpr.var "kH").eval env aenv = kH)
    (hlo : (GExpr.var "ppLow").eval env aenv = ppLow)
    (hhi : (GExpr.var "ppHigh").eval env aenv = ppHigh) :
    confinedIn env aenv (mpfSet ppLow ppHigh kL kH) ()
      (mpfBody (.var "kL") (.var "kH") (.var "ppLow") (.var "ppHigh") (.var "tOff")) := by
  refine confinedIn_forRange env aenv _ () "mL" (.lit 0) (.pow (.lit 2) (.var "kL")) _ ?_
  intro a ha
  simp only [eval_pow, eval_lit, hkL, Nat.zero_add] at ha
  simp only [eval_lit, Nat.zero_add]
  have hkH' : (GExpr.var "kH").eval (("mL", a) :: env) aenv = kH := by
    rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hkH
  have hlo' : (GExpr.var "ppLow").eval (("mL", a) :: env) aenv = ppLow := by
    rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hlo
  have hhi' : (GExpr.var "ppHigh").eval (("mL", a) :: env) aenv = ppHigh := by
    rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hhi
  have hmL' : (GExpr.var "mL").eval (("mL", a) :: env) aenv = a := by rw [eval_var_here]
  refine confinedIn_forRange _ aenv _ () "mH" (.lit 0) (.pow (.lit 2) (.var "kH")) _ ?_
  intro b hb
  simp only [eval_pow, eval_lit, hkH', Nat.zero_add] at hb
  simp only [eval_lit, Nat.zero_add]
  have hlo2 : (GExpr.var "ppLow").eval (("mH", b) :: ("mL", a) :: env) aenv = ppLow := by
    rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hlo'
  have hhi2 : (GExpr.var "ppHigh").eval (("mH", b) :: ("mL", a) :: env) aenv = ppHigh := by
    rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hhi'
  have hmL2 : (GExpr.var "mL").eval (("mH", b) :: ("mL", a) :: env) aenv = a := by
    rw [eval_var_skip _ _ _ _ _ (by decide)]; exact hmL'
  have hmH2 : (GExpr.var "mH").eval (("mH", b) :: ("mL", a) :: env) aenv = b := by
    rw [eval_var_here]
  -- both branches of the data-dependent `ite`
  refine confinedIn_ite _ aenv _ () _ _ _ ?_ (confinedIn_skip _ aenv _ ())
  refine confinedIn_ctrl _ aenv _ () _ _ ?_ ?_
  · exact Or.inl ⟨a, ha, by simp only [eval_add, hlo2, hmL2]⟩
  · exact confinedIn_Rz _ aenv _ () _ _
      (Or.inr ⟨b, hb, by simp only [eval_add, hhi2, hmH2]⟩)

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupLayout

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupLayout.eval_cons
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupLayout.ppBody_confinedIn
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupLayout.relBody_confinedIn
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupLayout.mpfBody_confinedIn
