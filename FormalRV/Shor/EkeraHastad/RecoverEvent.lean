import FormalRV.Shor.EkeraHastad.SourceEvent
import FormalRV.Shor.EkeraHastad.Recover

/-!
# The source's recoverable-outcome test denotes `Recover.Recoverable`

An audit source states Ekerå's recoverable event as a proposition-valued definition,

    define ehRecoverable(m, l, d, A, r, j, k) =
      bmodAbs(d*j + 2^m*k, 2^(l + m)) < A  ∧  (∀ a < r . a = 0 ∨ r ≤ bmodAbs(a*j, 2^(l + m)))

which the parser expands at its call site (`recoverableTest`). With `bmodAbs` the source's balanced
residue (`SourceEvent.bmodAbsBody`), the expanded test holds exactly when the outcome is
`Recoverable`: `|{dj + 2^m k}_{2^{l+m}}| < A` and every multiple `a·j`, `0 < a < r`, is at least `r`
from a multiple of `2^{l+m}` (`NoShort`). These are evaluator lemmas for the source syntax; no
probability model is introduced here.
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.RecoverEvent

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid)
open FormalRV.Shor.EkeraHastad.SourceEvent (bmodAbsBody evalF_bmodAbs)
open FormalRV.Shor.EkeraHastad.TailBound (arg)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable NoShort ehTail)

/-- The parser-expanded shape of `ehRecoverable(M, L, D, A, R, J, K)`. -/
def recoverableTest (M L D A R J K : SExpr) : SProp' :=
  .and
    (.cmp .lt (.app "bmodAbs" [.add (.mul D J) (.mul (.pow (.lit 2) M) K),
        .pow (.lit 2) (.add L M)]) A)
    (.allLt "a" R (.or (.cmp .eq (.var "a") (.lit 0))
      (.cmp .le R (.app "bmodAbs" [.mul (.var "a") J, .pow (.lit 2) (.add L M)]))))

/-- The contexts the test reads its operands in: the caller's, and the caller's with the bound
variable `a` set. -/
def Scope (c c' : Ctx) : Prop := c' = c ∨ ∃ i : ℕ, c' = c.withVar "a" (i : ℂ)

/-- ★★ **The expanded test is the recoverable event.** Each operand is read at the fuel the
evaluator uses for it: the `bmodAbs` arguments one level below the comparison. -/
theorem holds_recoverableTest_iff (de : DefEnv) (fuel : Nat) (c : Ctx)
    (uName nName : String) (hne : nName ≠ uName) (M L D A R J K : SExpr)
    (m ℓ d a r j k : Nat)
    (hfind : de.find? (fun p => p.1 == "bmodAbs") =
      some ("bmodAbs",
        { params := [uName, nName]
          second := []
          body := bmodAbsBody uName nName }))
    (hM : ∀ c', Scope c c' → SExpr.evalF de fuel c' M = (m : ℂ))
    (hL : ∀ c', Scope c c' → SExpr.evalF de fuel c' L = (ℓ : ℂ))
    (hJ : ∀ c', Scope c c' → SExpr.evalF de fuel c' J = (j : ℂ))
    (hD : SExpr.evalF de fuel c D = (d : ℂ))
    (hK : SExpr.evalF de fuel c K = (k : ℂ))
    (hA : SExpr.evalF de (fuel + 1) c A = (a : ℂ))
    (hR : ∀ c', Scope c c' → SExpr.evalF de (fuel + 1) c' R = (r : ℂ)) :
    SProp'.holds de (fuel + 1) c (recoverableTest M L D A R J K) ↔
      Recoverable ℓ m d a r j k := by
  have evalTwo (c' : Ctx) (fl : Nat) (E : SExpr) (e : Nat)
      (he : SExpr.evalF de fl c' E = (e : ℂ)) :
      SExpr.evalF de fl c' (.pow (.lit 2) E) = ((2 ^ e : Nat) : ℂ) := by
    rw [evalF_pow_any, evalF_lit_any, he, toI_natCast, zpow_natCast]
    norm_cast
  have hn : ∀ c', Scope c c' →
      SExpr.evalF de fuel c' (.pow (.lit 2) (.add L M)) = ((2 ^ (ℓ + m) : Nat) : ℂ) :=
    fun c' hc' ↦ evalTwo c' fuel _ (ℓ + m)
      (evalF_add_nat de fuel c' L M ℓ m (hL c' hc') (hM c' hc'))
  have hfirst : SExpr.evalF de (fuel + 1) c
      (.app "bmodAbs" [.add (.mul D J) (.mul (.pow (.lit 2) M) K), .pow (.lit 2) (.add L M)]) =
        ((|arg ℓ m d j k| : ℤ) : ℂ) := by
    rw [evalF_bmodAbs de fuel c uName nName hne _ _ (d * j + 2 ^ m * k) (2 ^ (ℓ + m))
      (by positivity) hfind
      (evalF_add_nat de fuel c _ _ _ _
        (evalF_mul_nat de fuel c D J d j hD (hJ c (Or.inl rfl)))
        (evalF_mul_nat de fuel c _ K (2 ^ m) k (evalTwo c fuel M m (hM c (Or.inl rfl))) hK))
      (hn c (Or.inl rfl))]
    simp only [arg]
    push_cast
    rfl
  have hsecond : ∀ i : ℕ, SExpr.evalF de (fuel + 1) (c.withVar "a" (i : ℂ))
      (.app "bmodAbs" [.mul (.var "a") J, .pow (.lit 2) (.add L M)]) =
        ((|cresid ((i : ℤ) * j) (2 ^ (ℓ + m))| : ℤ) : ℂ) := by
    intro i
    have hsc : Scope c (c.withVar "a" (i : ℂ)) := Or.inr ⟨i, rfl⟩
    have hav : SExpr.evalF de fuel (c.withVar "a" (i : ℂ)) (.var "a") = (i : ℂ) := by
      simp [evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    rw [evalF_bmodAbs de fuel _ uName nName hne _ _ (i * j) (2 ^ (ℓ + m)) (by positivity) hfind
      (evalF_mul_nat de fuel _ _ J i j hav (hJ _ hsc)) (hn _ hsc)]
    push_cast
    rfl
  have htoN : toN ((r : ℕ) : ℂ) = r := by simp [toN, toI]
  have h0 : toI (0 : ℂ) = 0 := by simp [toI]
  simp only [recoverableTest, SProp'.holds, CmpOp.rel]
  rw [hfirst, hA, toI_intCast, toI_natCast, hR c (Or.inl rfl), htoN]
  unfold Recoverable NoShort
  refine and_congr Iff.rfl ⟨fun h i hi0 hir ↦ ?_, fun h i hir ↦ ?_⟩
  · rcases h i hir with h1 | h1
    · have hav : SExpr.evalF de (fuel + 1) (c.withVar "a" (i : ℂ)) (.var "a") = (i : ℂ) := by
        simp [evalF_var_any, Ctx.withVar, Ctx.lookupVar]
      rw [hav, evalF_lit_any, toI_natCast] at h1
      push_cast at h1
      rw [h0] at h1
      omega
    · rw [hR _ (Or.inr ⟨i, rfl⟩), hsecond i, toI_natCast, toI_intCast] at h1
      exact h1
  · by_cases hi0 : i = 0
    · left
      have hav : SExpr.evalF de (fuel + 1) (c.withVar "a" (i : ℂ)) (.var "a") = (i : ℂ) := by
        simp [evalF_var_any, Ctx.withVar, Ctx.lookupVar]
      rw [hav, evalF_lit_any, toI_natCast, hi0]
      push_cast
      exact h0.symm
    · right
      rw [hR _ (Or.inr ⟨i, rfl⟩), hsecond i, toI_natCast, toI_intCast]
      exact h i (Nat.pos_of_ne_zero hi0) hir

/-! ## The failure bound -/

/-- The parsed body of `define ehTail(m, l, A, r) = 41/100*(2^(2*m)/A^2 + 2^m/A)
+ (2^(2*m)/2^(2*(l + m - 5)) + 2^m/2^(l + m - 5)) + 15*r^2/2^(l + m)`, over its parameter names. -/
def ehTailBody (m l A r : String) : SExpr :=
  .add (.add (.mul (.div (.lit 41) (.lit 100))
        (.add (.div (.pow (.lit 2) (.mul (.lit 2) (.var m))) (.pow (.var A) (.lit 2)))
          (.div (.pow (.lit 2) (.var m)) (.var A))))
      (.add (.div (.pow (.lit 2) (.mul (.lit 2) (.var m)))
          (.pow (.lit 2) (.mul (.lit 2) (.sub (.add (.var l) (.var m)) (.lit 5)))))
        (.div (.pow (.lit 2) (.var m)) (.pow (.lit 2) (.sub (.add (.var l) (.var m)) (.lit 5))))))
    (.div (.mul (.lit 15) (.pow (.var r) (.lit 2))) (.pow (.lit 2) (.add (.var l) (.var m))))

/-- The source's failure-bound expression computes `Recover.ehTail`. -/
theorem evalF_ehTailBody (de : DefEnv) (fuel : Nat) (c : Ctx) (mN lN AN rN : String)
    (m ℓ a r : Nat) (h5 : 5 ≤ ℓ + m)
    (hm : c.lookupVar mN = (m : ℂ)) (hl : c.lookupVar lN = (ℓ : ℂ))
    (hA : c.lookupVar AN = (a : ℂ)) (hr : c.lookupVar rN = (r : ℂ)) :
    SExpr.evalF de fuel c (ehTailBody mN lN AN rN) = ((ehTail ℓ m a r : ℝ) : ℂ) := by
  have hdiv : ∀ x y : SExpr, SExpr.evalF de fuel c (.div x y) =
      SExpr.evalF de fuel c x / SExpr.evalF de fuel c y := fun x y ↦ by simp [SExpr.evalF]
  have pw : ∀ (b E : SExpr) (x : ℂ) (e : ℕ), SExpr.evalF de fuel c b = x →
      SExpr.evalF de fuel c E = (e : ℂ) → SExpr.evalF de fuel c (.pow b E) = x ^ e := by
    intro b E x e hb hE
    rw [evalF_pow_any, hb, hE, toI_natCast, zpow_natCast]
  have two : SExpr.evalF de fuel c (.lit 2) = (2 : ℂ) := by rw [evalF_lit_any]; norm_num
  have vm : SExpr.evalF de fuel c (.var mN) = (m : ℂ) := by rw [evalF_var_any, hm]
  have vA : SExpr.evalF de fuel c (.var AN) = (a : ℂ) := by rw [evalF_var_any, hA]
  have vr : SExpr.evalF de fuel c (.var rN) = (r : ℂ) := by rw [evalF_var_any, hr]
  have e2m : SExpr.evalF de fuel c (.mul (.lit 2) (.var mN)) = ((2 * m : ℕ) : ℂ) := by
    rw [evalF_mul_any, two, vm]; push_cast; ring
  have eLm : SExpr.evalF de fuel c (.add (.var lN) (.var mN)) = ((ℓ + m : ℕ) : ℂ) := by
    rw [evalF_add_any, evalF_var_any, hl, vm]; push_cast; ring
  have eL5 : SExpr.evalF de fuel c (.sub (.add (.var lN) (.var mN)) (.lit 5)) =
      ((ℓ + m - 5 : ℕ) : ℂ) := by
    rw [evalF_sub_any, eLm, evalF_lit_any, Nat.cast_sub h5]
  have e2L5 : SExpr.evalF de fuel c (.mul (.lit 2) (.sub (.add (.var lN) (.var mN)) (.lit 5))) =
      ((2 * (ℓ + m - 5) : ℕ) : ℂ) := by
    rw [evalF_mul_any, two, eL5]; push_cast; ring
  have p1 := pw _ _ _ _ two e2m
  have p2 := pw _ _ _ 2 vA (by rw [evalF_lit_any])
  have p3 := pw _ _ _ _ two vm
  have p4 := pw _ _ _ _ two e2L5
  have p5 := pw _ _ _ _ two eL5
  have p6 := pw _ _ _ 2 vr (by rw [evalF_lit_any])
  have p7 := pw _ _ _ _ two eLm
  simp only [ehTailBody, evalF_add_any, evalF_mul_any, hdiv, p1, p2, p3, p4, p5, p6, p7, vA,
    evalF_lit_any]
  unfold ehTail
  push_cast
  ring

/-- ★★ **A call of the source's `ehTail` computes `Recover.ehTail`**, its arguments read one level
below the call. -/
theorem evalF_ehTail (de : DefEnv) (fuel : Nat) (c : Ctx) (M L A R : SExpr) (m ℓ a r : Nat)
    (h5 : 5 ≤ ℓ + m)
    (hfind : de.find? (fun p => p.1 == "ehTail") =
      some ("ehTail",
        { params := ["m", "l", "A", "r"]
          second := []
          body := ehTailBody "m" "l" "A" "r" }))
    (hM : SExpr.evalF de fuel c M = (m : ℂ)) (hL : SExpr.evalF de fuel c L = (ℓ : ℂ))
    (hA : SExpr.evalF de fuel c A = (a : ℂ)) (hR : SExpr.evalF de fuel c R = (r : ℂ)) :
    SExpr.evalF de (fuel + 1) c (.app "ehTail" [M, L, A, R]) = ((ehTail ℓ m a r : ℝ) : ℂ) := by
  rw [evalF_app_any de fuel c "ehTail" "ehTail" [M, L, A, R] _ hfind]
  apply evalF_ehTailBody de fuel _ "m" "l" "A" "r" m ℓ a r h5 <;>
    simp [Ctx.lookupVar, hM, hL, hA, hR]

#verify_clean holds_recoverableTest_iff
#verify_clean evalF_ehTailBody
#verify_clean evalF_ehTail

end FormalRV.Shor.EkeraHastad.RecoverEvent
