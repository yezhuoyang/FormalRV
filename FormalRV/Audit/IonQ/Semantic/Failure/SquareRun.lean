import FormalRV.Audit.IonQ.Semantic.Failure.SquareOps

/-!
# The square-subtract's failing targets

The square-subtract on a target `T` with the argument `X` fixed is a run of twenty-six steps
(`Count.Step`), each a modular operation on the target that adds a constant modulo `p` when
exact.  Each step's failing targets are counted where it reads (`SquareOps`), and the run's
failing targets are at most the sum (`Count.card_run`).

* `wrapStep`, `digitStep`, `wrapSubStep`, `cdigStep`, `canonStep`: the operations as steps;
* `run_digits`, `run_cdigs`, `digitSteps`, `cdigSteps`: chains of digits as runs;
* `SqParams`, `sqSteps`, `sqSteps_ok`: the square-subtract's steps, and a run that meets them
  meets `SquareSubExact`, `squareSubOk` and leaves a reduced target, when `iqAddCMinus`'s chains
  on `H` and `G` (which read the argument only) are exact;
* `sqBad`, `card_not_squareSub`: **the square-subtract fails on at most `sqBad` reduced targets**;
* `cmHG_secp`: at secp256k1's constant the chains on `H` and `G` are exact for every argument.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Failure

open Finset
open FormalRV.Audit.IonQ.Compilation.Run
open scoped Classical

/-! ## The square-subtract's operations as steps -/

/-- **A wrap addition into the top `w` bits, with its phase comparison, as a step.** -/
noncomputable def wrapStep (n w kap del t K X : Nat) (hn : t + w = n) (hK : K ≤ 2 ^ n)
    (hdw : del ≤ w) (hk : kap ≤ t + w - del) : Step (2 ^ n - K) (2 ^ n) where
  val := wrapVal w kap t K X
  ok := fun V ↦ WrapExact w kap t K X V ∧ wrapOk w kap del t K X V
  shift := 2 ^ t * ((X % 2 ^ w : ℕ) : ZMod (2 ^ n - K))
  bad := K * 2 ^ (n - kap) + 2 ^ (n - del)
  hval := fun V _ h ↦ wrapVal_zmod hn hK h.1
  hlt := fun V hV _ ↦ by subst hn; exact wrapVal_lt hV (by omega)
  hbad := by
    intro _
    subst hn
    refine (card_le_card fun V hV ↦ ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_not_wrapExact (K := K) (X := X) (by omega))
        (card_not_wrapOk (K := K) (X := X) hdw hk le_rfl)))
    simp only [mem_filter, mem_union, not_and_or] at hV ⊢
    rcases hV with ⟨hV, h | h⟩
    · exact Or.inl ⟨hV, h⟩
    · exact Or.inr ⟨hV, h⟩

/-- **A digit into the window from `t`, as a step.** -/
noncomputable def digitStep (sg n kap K w rr t X : Nat) (hk : kap ≤ n) (hK : K ≤ 2 ^ kap)
    (htw : t + (w + rr) ≤ n) : Step (2 ^ n - K) (2 ^ n) where
  val := digitVal sg n kap K w rr t X
  ok := DigitExact sg n kap K w rr t X
  shift := (dSign sg : ZMod (2 ^ n - K)) * ((2 ^ t * (X % 2 ^ w) : ℕ) : ZMod (2 ^ n - K))
  bad := K + 3 * (K * 2 ^ (n - kap)) + 2 * 2 ^ (n - rr)
  hval := fun V _ h ↦ by
    have e := congrArg (Int.cast : ℤ → ZMod (2 ^ n - K)) (digitVal_int h)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at e
    exact e
  hlt := fun V hV _ ↦ digitVal_lt hV htw
  hbad := by
    intro _
    refine (card_le_card fun V hV ↦ ?_).trans (card_not_digitExact (sg := sg) (X := X) hk hK htw)
    simp only [mem_filter] at hV ⊢
    exact hV

/-- **A wrap subtraction from the top `w` bits, with its phase comparison, as a step.** -/
noncomputable def wrapSubStep (n w kap del t K X : Nat) (hn : t + w = n) (hK : K ≤ 2 ^ n)
    (hKk : K ≤ 2 ^ kap) (hdw : del ≤ w) (hk : kap ≤ t + w - del) : Step (2 ^ n - K) (2 ^ n) where
  val := wrapSubVal w kap t K X
  ok := fun V ↦ WrapSubExact w kap t K X V ∧ wrapOk w kap del t K X (complCVal (t + w) kap K V)
  shift := -(2 ^ t * ((X % 2 ^ w : ℕ) : ZMod (2 ^ n - K)))
  bad := 3 * K + 4 * (K * 2 ^ (n - kap)) + 2 ^ (n - del)
  hval := fun V _ h ↦ by rw [wrapSubVal_zmod hn hK h.1, sub_eq_add_neg]
  hlt := fun V _ _ ↦ by subst hn; exact wrapSubVal_lt _ _ _ _ _ _
  hbad := by
    intro _
    subst hn
    refine (card_le_card fun V hV ↦ ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_not_wrapSubExact (X := X) (by omega) hKk)
        (card_not_wrapOk_complC (K := K) (X := X) hdw hk)))
    simp only [mem_filter, mem_union, not_and_or] at hV ⊢
    rcases hV with ⟨hV, h | h⟩
    · exact Or.inl ⟨hV, h⟩
    · exact Or.inr ⟨hV, h⟩

/-- **A wrap digit at `d`, with its phase comparison, as a step**: a wrap addition or a wrap
subtraction into the top `n − d` bits. -/
noncomputable def cdigStep (sg n kap del K d X : Nat) (hd : d ≤ n) (hK : K ≤ 2 ^ n)
    (hKk : K ≤ 2 ^ kap) (hdw : del ≤ n - d) (hk : kap ≤ n - del) : Step (2 ^ n - K) (2 ^ n) where
  val := cdigVal sg n kap K d X
  ok := fun V ↦ CDigExact sg n kap K d X V ∧ cdigOk sg n kap del K d X V
  shift := (dSign sg : ZMod (2 ^ n - K)) * 2 ^ d * ((X % 2 ^ (n - d) : ℕ) : ZMod (2 ^ n - K))
  bad := 3 * K + 4 * (K * 2 ^ (n - kap)) + 2 ^ (n - del)
  hval := fun V _ h ↦ cdigVal_zmod hd hK h.1
  hlt := fun V hV _ ↦ cdigVal_lt hV hd (by omega)
  hbad := by
    intro _
    have hn : d + (n - d) = n := Nat.add_sub_cancel' hd
    by_cases hs : sg = 0
    · have h1 := card_not_wrapExact (w := n - d) (t := d) (kap := kap) (K := K) (X := X)
        (by omega)
      have h2 := card_not_wrapOk (w := n - d) (t := d) (kap := kap) (del := del) (K := K)
        (X := X) (N := 2 ^ (d + (n - d))) hdw (by omega) le_rfl
      rw [hn] at h1 h2
      refine le_trans (card_le_card fun V hV ↦ ?_) ((card_union_le _ _).trans
        ((Nat.add_le_add h1 h2).trans ?_))
      · simp only [mem_filter, mem_union, CDigExact, cdigOk, ite_eq_left hs, not_and_or] at hV ⊢
        rcases hV with ⟨hV, h | h⟩
        · exact Or.inl ⟨hV, h⟩
        · exact Or.inr ⟨hV, h⟩
      · linarith
    · have h1 := card_not_wrapSubExact (w := n - d) (t := d) (kap := kap) (K := K) (X := X)
        (by omega) hKk
      have h2 : ((range (2 ^ n)).filter (fun V ↦
          ¬ wrapOk (n - d) kap del d K X (complCVal (d + (n - d)) kap K V))).card ≤
          2 ^ (n - del) := by
        have := card_not_wrapOk_complC (w := n - d) (t := d) (kap := kap) (del := del) (K := K)
          (X := X) hdw (by omega)
        rw [show 2 ^ (d + (n - d)) = 2 ^ n by rw [hn],
          show d + (n - d) - del = n - del by omega] at this
        exact this
      rw [hn] at h1
      refine le_trans (card_le_card fun V hV ↦ ?_) ((card_union_le _ _).trans
        (Nat.add_le_add h1 h2))
      simp only [mem_filter, mem_union, CDigExact, cdigOk, ite_eq_right hs, not_and_or] at hV ⊢
      rcases hV with ⟨hV, h | h⟩
      · exact Or.inl ⟨hV, h⟩
      · exact Or.inr ⟨hV, h⟩

/-- **The reduced output, as a step**: the identity, failing on the `K` values `[p, 2^n)`. -/
def canonStep (n K : Nat) (hK : K ≤ 2 ^ n) : Step (2 ^ n - K) (2 ^ n) where
  val := id
  ok := fun V ↦ V < 2 ^ n - K
  shift := 0
  bad := K
  hval := fun _ _ _ ↦ by simp
  hlt := fun _ hV _ ↦ hV
  hbad := by
    intro _
    refine (card_le_card (t := Ico (2 ^ n - K) (2 ^ n)) fun V hV ↦ ?_).trans
      (by rw [Nat.card_Ico]; omega)
    simp only [mem_filter, mem_range, mem_Ico, not_lt] at hV ⊢
    exact ⟨hV.2, hV.1⟩

/-! ## Chains of digits as runs -/

/-- **Digits as a run**: the run of the first `k` digit steps is the chain of digits, value and
condition. -/
theorem run_digits {p N : Nat} (f : Nat → Step p N) (sg t : Nat → Nat) (n kap K w rr S : Nat)
    (hv : ∀ j, (f j).val = digitVal (sg j) n kap K w rr (t j) S)
    (ho : ∀ j V, (f j).ok V ↔ DigitExact (sg j) n kap K w rr (t j) S V) :
    ∀ k V, runVal ((List.range k).map f) V = digitsVal sg t n kap K w rr S k V ∧
      (RunOk ((List.range k).map f) V ↔ DigitsExact sg t n kap K w rr S k V)
  | 0, V => ⟨rfl, by simp [RunOk, DigitsExact]⟩
  | k + 1, V => by
    obtain ⟨h1, h2⟩ := run_digits f sg t n kap K w rr S hv ho k V
    rw [List.range_succ, List.map_append, runVal_append, runOk_append, h1]
    refine ⟨?_, ?_⟩
    · show (f k).val (digitsVal sg t n kap K w rr S k V) = _
      rw [hv]; rfl
    · rw [h2]
      show _ ∧ ((f k).ok (digitsVal sg t n kap K w rr S k V) ∧ True) ↔ _
      rw [ho, and_true]; rfl

/-- **Wrap digits as a run**: the run of the first `k` wrap digit steps is the chain of wrap
digits, value, condition and phase comparisons. -/
theorem run_cdigs {p N : Nat} (f : Nat → Step p N) (sg t : Nat → Nat) (n kap del K S : Nat)
    (hv : ∀ j, (f j).val = cdigVal (sg j) n kap K (t j) S)
    (ho : ∀ j V, (f j).ok V ↔
      CDigExact (sg j) n kap K (t j) S V ∧ cdigOk (sg j) n kap del K (t j) S V) :
    ∀ k V, runVal ((List.range k).map f) V = cdigsVal sg t n kap K S k V ∧
      (RunOk ((List.range k).map f) V ↔ CDigsExact sg t n kap K S k V ∧
        ∀ i < k, cdigOk (sg i) n kap del K (t i) S (cdigsVal sg t n kap K S i V))
  | 0, V => ⟨rfl, by simp [RunOk, CDigsExact]⟩
  | k + 1, V => by
    obtain ⟨h1, h2⟩ := run_cdigs f sg t n kap del K S hv ho k V
    rw [List.range_succ, List.map_append, runVal_append, runOk_append, h1]
    refine ⟨?_, ?_⟩
    · show (f k).val (cdigsVal sg t n kap K S k V) = _
      rw [hv]; rfl
    · rw [h2]
      show _ ∧ ((f k).ok (cdigsVal sg t n kap K S k V) ∧ True) ↔ _
      rw [ho, and_true]
      constructor
      · rintro ⟨⟨hc, hi⟩, he, ho'⟩
        refine ⟨⟨hc, he⟩, fun i hi' ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
        · exact hi i hi'
        · exact ho'
      · rintro ⟨⟨hc, he⟩, hi⟩
        exact ⟨⟨hc, fun i hi' ↦ hi i (by omega)⟩, he, hi k (by omega)⟩

/-- Five digits as steps. -/
noncomputable def digitSteps (sg t : Nat → Nat) (n kap K w rr S : Nat) (hk : kap ≤ n)
    (hK : K ≤ 2 ^ kap) (htw : ∀ j, t j + (w + rr) ≤ n) : List (Step (2 ^ n - K) (2 ^ n)) :=
  (List.range 5).map (fun j ↦ digitStep (sg j) n kap K w rr (t j) S hk hK (htw j))

theorem runVal_digitSteps {sg t : Nat → Nat} {n kap K w rr S : Nat} {hk : kap ≤ n}
    {hK : K ≤ 2 ^ kap} {htw : ∀ j, t j + (w + rr) ≤ n} (V : Nat) :
    runVal (digitSteps sg t n kap K w rr S hk hK htw) V = digitsVal sg t n kap K w rr S 5 V :=
  (run_digits _ sg t n kap K w rr S (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) 5 V).1

theorem runOk_digitSteps {sg t : Nat → Nat} {n kap K w rr S : Nat} {hk : kap ≤ n}
    {hK : K ≤ 2 ^ kap} {htw : ∀ j, t j + (w + rr) ≤ n} (V : Nat) :
    RunOk (digitSteps sg t n kap K w rr S hk hK htw) V ↔ DigitsExact sg t n kap K w rr S 5 V :=
  (run_digits _ sg t n kap K w rr S (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) 5 V).2

/-- Five wrap digits as steps. -/
noncomputable def cdigSteps (sg t : Nat → Nat) (n kap del K S : Nat) (ht : ∀ j, t j ≤ n)
    (hK : K ≤ 2 ^ n) (hKk : K ≤ 2 ^ kap) (hdt : ∀ j, del ≤ n - t j) (hk : kap ≤ n - del) :
    List (Step (2 ^ n - K) (2 ^ n)) :=
  (List.range 5).map (fun j ↦ cdigStep (sg j) n kap del K (t j) S (ht j) hK hKk (hdt j) hk)

theorem runVal_cdigSteps {sg t : Nat → Nat} {n kap del K S : Nat} {ht : ∀ j, t j ≤ n}
    {hK : K ≤ 2 ^ n} {hKk : K ≤ 2 ^ kap} {hdt : ∀ j, del ≤ n - t j} {hk : kap ≤ n - del}
    (V : Nat) :
    runVal (cdigSteps sg t n kap del K S ht hK hKk hdt hk) V = cdigsVal sg t n kap K S 5 V :=
  (run_cdigs _ sg t n kap del K S (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) 5 V).1

theorem runOk_cdigSteps {sg t : Nat → Nat} {n kap del K S : Nat} {ht : ∀ j, t j ≤ n}
    {hK : K ≤ 2 ^ n} {hKk : K ≤ 2 ^ kap} {hdt : ∀ j, del ≤ n - t j} {hk : kap ≤ n - del}
    (V : Nat) :
    RunOk (cdigSteps sg t n kap del K S ht hK hKk hdt hk) V ↔
      CDigsExact sg t n kap K S 5 V ∧ cdigs5Ok sg t n kap del K S V :=
  (run_cdigs _ sg t n kap del K S (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) 5 V).2

/-! ## The square-subtract as a run -/

/-- The facts of the parameters the square-subtract's steps use: an even width, the low `kap`
bits and the comparisons' `del` bits inside a half, and every digit with its pad inside the
target. -/
structure SqParams (t : Nat → Nat) (n kap del K gw rr : Nat) : Prop where
  half : n / 2 + n / 2 = n
  K2n : K ≤ 2 ^ n
  Kk : K ≤ 2 ^ kap
  kh : kap ≤ n / 2
  dh : del ≤ n / 2
  kd : kap ≤ n / 2 + n / 2 - del
  tLow : ∀ j, t j + (n - n / 2 + rr) ≤ n
  tCross : ∀ j, t j + (n + 2 - n / 2 + rr) ≤ n
  tn : ∀ j, t j ≤ n
  dt : ∀ j, del ≤ n - t j
  gr : 0 + (gw + rr) ≤ n

theorem SqParams.kn {t : Nat → Nat} {n kap del K gw rr : Nat} (P : SqParams t n kap del K gw rr) :
    kap ≤ n := by have := P.kh; omega

theorem SqParams.knd {t : Nat → Nat} {n kap del K gw rr : Nat}
    (P : SqParams t n kap del K gw rr) : kap ≤ n - del := by
  have := P.kd; have := P.half; omega

/-- **The square-subtract's steps** on a target, for the argument `X`: the low part (a wrap
addition at half the width, five digits, a wrap subtraction), the high part (a wrap addition,
five digits, five wrap digits with their signs flipped, the subtraction of `G`), the cross part (a
wrap subtraction at half the width, five digits with their signs flipped), and the reduced
output. -/
noncomputable def sqSteps (sg t : Nat → Nat) (n kap del K gw hw rr X : Nat)
    (P : SqParams t n kap del K gw rr) : List (Step (2 ^ n - K) (2 ^ n)) :=
  [wrapStep n (n / 2) kap del (n / 2) K ((X % 2 ^ (n / 2)) ^ 2) P.half P.K2n P.dh P.kd] ++
  (digitSteps sg t n kap K (n - n / 2) rr ((X % 2 ^ (n / 2)) ^ 2 >>> (n / 2)) P.kn P.Kk
      P.tLow ++
  ([wrapSubStep n n kap del 0 K ((X % 2 ^ (n / 2)) ^ 2) (Nat.zero_add n) P.K2n P.Kk
      (by have := P.dh; omega) (by rw [Nat.zero_add]; exact P.knd)] ++
  ([wrapStep n (n / 2) kap del (n / 2) K ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2) P.half P.K2n P.dh
      P.kd] ++
  (digitSteps sg t n kap K (n - n / 2) rr ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2 >>> (n / 2)) P.kn
      P.Kk P.tLow ++
  (cdigSteps (fun i ↦ 1 - sg i) t n kap del K ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2) P.tn P.K2n
      P.Kk P.dt P.knd ++
  ([digitStep 1 n kap K gw rr 0 (cmG sg t n gw hw ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2)) P.kn P.Kk
      P.gr] ++
  ([wrapSubStep n (n / 2) kap del (n / 2) K (sqCrossS n X) P.half P.K2n P.Kk P.dh P.kd] ++
  (digitSteps (fun i ↦ 1 - sg i) t n kap K (n + 2 - n / 2) rr (sqCrossS n X >>> (n / 2)) P.kn
      P.Kk P.tCross ++
  [canonStep n K P.K2n]))))))))

/-- **A run of the square-subtract's steps meets its conditions**: the target's exactness, no
sign, and a reduced output, given that `iqAddCMinus`'s chains on `H` and `G`, which read the
argument only, are exact. -/
theorem sqSteps_ok {sg t : Nat → Nat} {n kap del K gw hw rr X : Nat}
    (P : SqParams t n kap del K gw rr)
    (hHG : ChainOk (fun i ↦ hsVal (sg i) (t i) n hw ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2))
        (fun i H ↦ HsExact (sg i) (t i) n hw ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2) H) 5 0 ∧
      ChainOk (fun i ↦ gVal (sg i) gw hw (t i) (cmH sg t n hw ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2)))
        (fun i G ↦ GExact (sg i) gw hw (t i)
          (cmH sg t n hw ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2)) G) 5 0 ∧
      cmG sg t n gw hw ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2) < 2 ^ gw)
    {T : Nat} (h : RunOk (sqSteps sg t n kap del K gw hw rr X P) T) :
    SquareSubExact sg t n kap K gw hw rr X T ∧ squareSubOk sg t n kap del K gw hw rr X T ∧
      squareSubVal sg t n kap K gw hw rr X T < 2 ^ n - K := by
  unfold sqSteps at h
  simp only [runOk_append, runOk_digitSteps, runVal_digitSteps, runOk_cdigSteps,
    runVal_cdigSteps, RunOk, runVal, and_true] at h
  obtain ⟨hwL, hdL, hsL, hwM, hdM, ⟨hcM, hcO⟩, hG, hsC, hdC, hcan⟩ := h
  simp only [wrapStep, digitStep, wrapSubStep, canonStep] at hwL hsL hwM hG hsC hcan
  rw [Nat.zero_add] at hsL
  refine ⟨⟨⟨hwL.1, hdL, hsL.1⟩, ⟨hwM.1, hdM, hHG.1, hHG.2.1, hHG.2.2, hcM, ?_⟩, ⟨hsC.1, hdC⟩⟩,
    ⟨⟨hwL.2, hsL.2⟩, ⟨hwM.2, hcO⟩, hsC.2⟩, hcan⟩
  simpa [DigitExact] using! hG

/-- **The square-subtract's count**: two wrap additions, seven wrap subtractions (two halves and
five wrap digits), sixteen digits (with the subtraction of `G`) and the reduced output. -/
def sqBad (n kap del K rr : Nat) : Nat :=
  2 * (K * 2 ^ (n - kap) + 2 ^ (n - del)) +
    7 * (3 * K + 4 * (K * 2 ^ (n - kap)) + 2 ^ (n - del)) +
    16 * (K + 3 * (K * 2 ^ (n - kap)) + 2 * 2 ^ (n - rr)) + K

theorem sqSteps_bad {sg t : Nat → Nat} {n kap del K gw hw rr X : Nat}
    (P : SqParams t n kap del K gw rr) :
    ((sqSteps sg t n kap del K gw hw rr X P).map Step.bad).sum = sqBad n kap del K rr := by
  simp only [sqSteps, digitSteps, cdigSteps, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.range_succ, List.range_zero, List.nil_append,
    wrapStep, digitStep, wrapSubStep, cdigStep, canonStep, sqBad]
  ring

/-- **The square-subtract fails on at most `sqBad` reduced targets**, the argument fixed: its
exactness, its signs or a reduced output, given that `iqAddCMinus`'s chains on `H` and `G` are
exact for the argument. -/
theorem card_not_squareSub {sg t : Nat → Nat} {n kap del K gw hw rr X : Nat}
    (P : SqParams t n kap del K gw rr)
    (hHG : ChainOk (fun i ↦ hsVal (sg i) (t i) n hw ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2))
        (fun i H ↦ HsExact (sg i) (t i) n hw ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2) H) 5 0 ∧
      ChainOk (fun i ↦ gVal (sg i) gw hw (t i) (cmH sg t n hw ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2)))
        (fun i G ↦ GExact (sg i) gw hw (t i)
          (cmH sg t n hw ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2)) G) 5 0 ∧
      cmG sg t n gw hw ((X >>> (n / 2) % 2 ^ (n / 2)) ^ 2) < 2 ^ gw) :
    ((range (2 ^ n - K)).filter (fun T ↦ ¬ (SquareSubExact sg t n kap K gw hw rr X T ∧
      squareSubOk sg t n kap del K gw hw rr X T ∧
        squareSubVal sg t n kap K gw hw rr X T < 2 ^ n - K))).card ≤ sqBad n kap del K rr := by
  rw [← sqSteps_bad (sg := sg) (hw := hw) (X := X) P]
  refine (card_le_card fun T hT ↦ ?_).trans (card_run (sqSteps sg t n kap del K gw hw rr X P)
    (fun _ ↦ True) id 0 (fun x _ _ ↦ by simp) (fun x hx _ ↦ by simp only [id]; omega))
  simp only [mem_filter] at hT ⊢
  exact ⟨hT.1, trivial, fun h ↦ hT.2 (sqSteps_ok P hHG h)⟩

/-! ## `H` and `G` at secp256k1's constant -/

/-- **`iqAddCMinus`'s registers at secp256k1's constant**: for the digits `32, 10, −6, 4, 0` of
`K = 2^32 + 977`, `H` (33 bits) and `G` (65 bits) take every number `S` of 256 bits exactly, with
no overflow and no borrow: `H ≤ 2^32 + 1037` and `G = K·H < 2^65`. -/
theorem cmHG_secp {sg t : Nat → Nat} (hs0 : sg 0 = 0) (hs1 : sg 1 = 0) (hs2 : sg 2 = 1)
    (hs3 : sg 3 = 0) (hs4 : sg 4 = 0) (ht0 : t 0 = 32) (ht1 : t 1 = 10) (ht2 : t 2 = 6)
    (ht3 : t 3 = 4) (ht4 : t 4 = 0) {S : Nat} (hS : S < 2 ^ 256) :
    ChainOk (fun i ↦ hsVal (sg i) (t i) 256 33 S) (fun i H ↦ HsExact (sg i) (t i) 256 33 S H) 5 0 ∧
      ChainOk (fun i ↦ gVal (sg i) 65 33 (t i) (cmH sg t 256 33 S))
        (fun i G ↦ GExact (sg i) 65 33 (t i) (cmH sg t 256 33 S) G) 5 0 ∧
      cmG sg t 256 65 33 S < 2 ^ 65 := by
  -- the slices of `S`
  have ha : S / 2 ^ 224 < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hS
  have hb : S / 2 ^ 246 < 2 ^ 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hS
  have hc : S / 2 ^ 250 ≤ S / 2 ^ 224 := Nat.div_le_div_left (by norm_num) (by positivity)
  have hd : S / 2 ^ 252 < 2 ^ 4 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hS
  -- `H`'s chain
  have e0 : HsExact (sg 0) (t 0) 256 33 S 0 := by
    rw [hs0, ht0]; exact Or.inr ⟨by norm_num, Or.inl rfl⟩
  have v1 : hsVal (sg 0) (t 0) 256 33 S 0 = S / 2 ^ 224 := by
    have := hsVal_int hS (by rw [ht0]; norm_num) e0
    rw [hs0, ht0] at this ⊢
    norm_num [dSign] at this ⊢
    omega
  have e1 : HsExact (sg 1) (t 1) 256 33 S (S / 2 ^ 224) := by
    rw [hs1, ht1]; exact Or.inr ⟨by norm_num; omega, Or.inl rfl⟩
  have v2 : hsVal (sg 1) (t 1) 256 33 S (S / 2 ^ 224) = S / 2 ^ 224 + S / 2 ^ 246 := by
    have := hsVal_int hS (by rw [ht1]; norm_num) e1
    rw [hs1, ht1] at this ⊢
    norm_num [dSign] at this ⊢
    omega
  have e2 : HsExact (sg 2) (t 2) 256 33 S (S / 2 ^ 224 + S / 2 ^ 246) := by
    rw [hs2, ht2]
    refine Or.inr ⟨by norm_num; omega, Or.inr ?_⟩
    have : S / 2 ^ 250 < 2 ^ 6 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hS
    rw [Nat.shiftRight_eq_div_pow, show 256 - 6 = 250 by norm_num, Nat.mod_eq_of_lt this]
    omega
  have v3 : hsVal (sg 2) (t 2) 256 33 S (S / 2 ^ 224 + S / 2 ^ 246) =
      S / 2 ^ 224 + S / 2 ^ 246 - S / 2 ^ 250 := by
    have := hsVal_int hS (by rw [ht2]; norm_num) e2
    rw [hs2, ht2] at this ⊢
    norm_num [dSign] at this ⊢
    omega
  have e3 : HsExact (sg 3) (t 3) 256 33 S (S / 2 ^ 224 + S / 2 ^ 246 - S / 2 ^ 250) := by
    rw [hs3, ht3]; exact Or.inr ⟨by norm_num; omega, Or.inl rfl⟩
  have v4 : hsVal (sg 3) (t 3) 256 33 S (S / 2 ^ 224 + S / 2 ^ 246 - S / 2 ^ 250) =
      S / 2 ^ 224 + S / 2 ^ 246 - S / 2 ^ 250 + S / 2 ^ 252 := by
    have := hsVal_int hS (by rw [ht3]; norm_num) e3
    rw [hs3, ht3] at this ⊢
    norm_num [dSign] at this ⊢
    omega
  have e4 : HsExact (sg 4) (t 4) 256 33 S
      (S / 2 ^ 224 + S / 2 ^ 246 - S / 2 ^ 250 + S / 2 ^ 252) := by
    rw [ht4]; exact Or.inl rfl
  have v5 : hsVal (sg 4) (t 4) 256 33 S (S / 2 ^ 224 + S / 2 ^ 246 - S / 2 ^ 250 + S / 2 ^ 252) =
      S / 2 ^ 224 + S / 2 ^ 246 - S / 2 ^ 250 + S / 2 ^ 252 := by
    unfold hsVal; rw [ht4, ite_eq_left rfl]
  have hH : cmH sg t 256 33 S = S / 2 ^ 224 + S / 2 ^ 246 - S / 2 ^ 250 + S / 2 ^ 252 := by
    unfold cmH
    simp only [chainVal]
    rw [v1, v2, v3, v4, v5]
  refine ⟨⟨⟨⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact e0
  · simp only [chainVal]; rw [v1]; exact e1
  · simp only [chainVal]; rw [v1, v2]; exact e2
  · simp only [chainVal]; rw [v1, v2, v3]; exact e3
  · simp only [chainVal]; rw [v1, v2, v3, v4]; exact e4
  -- `G`'s chain, with `H ≤ 2^32 + 1037`
  have hHb : cmH sg t 256 33 S ≤ 2 ^ 32 + 1037 := by rw [hH]; omega
  unfold cmG
  generalize cmH sg t 256 33 S = H at hHb ⊢
  have g0 : GExact (sg 0) 65 33 (t 0) H 0 := by
    rw [hs0, ht0]; refine ⟨by norm_num, by norm_num, by omega, ?_⟩; norm_num; omega
  have w1 : gVal (sg 0) 65 33 (t 0) H 0 = 2 ^ 32 * H := by
    have := gVal_int g0; rw [hs0, ht0] at this ⊢; norm_num [dSign] at this ⊢; omega
  have g1 : GExact (sg 1) 65 33 (t 1) H (2 ^ 32 * H) := by
    rw [hs1, ht1]; refine ⟨by omega, by norm_num, by omega, ?_⟩; norm_num; omega
  have w2 : gVal (sg 1) 65 33 (t 1) H (2 ^ 32 * H) = 2 ^ 32 * H + 2 ^ 10 * H := by
    have := gVal_int g1; rw [hs1, ht1] at this ⊢; norm_num [dSign] at this ⊢; omega
  have g2 : GExact (sg 2) 65 33 (t 2) H (2 ^ 32 * H + 2 ^ 10 * H) := by
    rw [hs2, ht2]; refine ⟨by omega, by norm_num, by omega, ?_⟩; norm_num; omega
  have w3 : gVal (sg 2) 65 33 (t 2) H (2 ^ 32 * H + 2 ^ 10 * H) =
      2 ^ 32 * H + 2 ^ 10 * H - 2 ^ 6 * H := by
    have := gVal_int g2; rw [hs2, ht2] at this ⊢; norm_num [dSign] at this ⊢; omega
  have g3 : GExact (sg 3) 65 33 (t 3) H (2 ^ 32 * H + 2 ^ 10 * H - 2 ^ 6 * H) := by
    rw [hs3, ht3]; refine ⟨by omega, by norm_num, by omega, ?_⟩; norm_num; omega
  have w4 : gVal (sg 3) 65 33 (t 3) H (2 ^ 32 * H + 2 ^ 10 * H - 2 ^ 6 * H) =
      2 ^ 32 * H + 2 ^ 10 * H - 2 ^ 6 * H + 2 ^ 4 * H := by
    have := gVal_int g3; rw [hs3, ht3] at this ⊢; norm_num [dSign] at this ⊢; omega
  have g4 : GExact (sg 4) 65 33 (t 4) H (2 ^ 32 * H + 2 ^ 10 * H - 2 ^ 6 * H + 2 ^ 4 * H) := by
    rw [hs4, ht4]; refine ⟨by omega, by norm_num, by omega, ?_⟩; norm_num; omega
  have w5 : gVal (sg 4) 65 33 (t 4) H (2 ^ 32 * H + 2 ^ 10 * H - 2 ^ 6 * H + 2 ^ 4 * H) =
      2 ^ 32 * H + 2 ^ 10 * H - 2 ^ 6 * H + 2 ^ 4 * H + H := by
    have := gVal_int g4; rw [hs4, ht4] at this ⊢; norm_num [dSign] at this ⊢; omega
  refine ⟨⟨⟨⟨⟨⟨trivial, g0⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [chainVal]; rw [w1]; exact g1
  · simp only [chainVal]; rw [w1, w2]; exact g2
  · simp only [chainVal]; rw [w1, w2, w3]; exact g3
  · simp only [chainVal]; rw [w1, w2, w3, w4]; exact g4
  · simp only [chainVal]; rw [w1, w2, w3, w4, w5]; omega

end FormalRV.Audit.IonQ.Failure
