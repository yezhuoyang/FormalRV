import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity

/-!
# Counting failing inputs

Generic counts for the failure bound: the numbers below `2^n` whose window of bits lies in a set,
and the inputs whose image under a map that shifts by a constant modulo `p` lies in a set.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Failure

open Finset

/-- **A window of bits**: the numbers below `2^n` whose bits `[t, t + m)` lie in `B` are at most
`|B|·2^(n − m)`. -/
theorem card_window_le (n t m : Nat) (htm : t + m ≤ n) (B : Finset Nat) :
    ((range (2 ^ n)).filter (fun v ↦ v / 2 ^ t % 2 ^ m ∈ B)).card ≤
      B.card * 2 ^ (n - m) := by
  have hinj : Set.InjOn (fun v ↦ (v / 2 ^ t % 2 ^ m, v % 2 ^ t, v / 2 ^ (t + m)))
      ((range (2 ^ n)).filter (fun v ↦ v / 2 ^ t % 2 ^ m ∈ B) : Set Nat) := by
    intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have ea := Nat.mod_add_div a (2 ^ t)
    have eb := Nat.mod_add_div b (2 ^ t)
    have fa := Nat.mod_add_div (a / 2 ^ t) (2 ^ m)
    have fb := Nat.mod_add_div (b / 2 ^ t) (2 ^ m)
    rw [Nat.div_div_eq_div_mul, ← pow_add] at fa fb
    rw [h1, h3] at fa
    rw [h2, fa.symm.trans fb] at ea
    exact ea.symm.trans eb
  refine (card_le_card_of_injOn (t := B ×ˢ (range (2 ^ t) ×ˢ range (2 ^ (n - t - m)))) _
    (fun v hv ↦ ?_) hinj).trans ?_
  · simp only [mem_coe, mem_filter, mem_range] at hv
    simp only [mem_coe, mem_product, mem_range]
    refine ⟨hv.2, Nat.mod_lt _ (by positivity), ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show n - t - m + (t + m) = n by omega]
    exact hv.1
  · rw [card_product, card_product, card_range, card_range, ← pow_add]
    exact le_of_eq (by congr 2; omega)

/-- The numbers below `N` in a set below `N`'s count: a filter of `range N` by membership. -/
theorem card_filter_mem_le (N : Nat) (B : Finset Nat) :
    ((range N).filter (fun v ↦ v ∈ B)).card ≤ B.card :=
  card_le_card fun _ h ↦ (mem_filter.mp h).2

/-- **Inputs shifted by a constant modulo `p`**: if `g` sends each input `x < p` meeting `G` to a
value below `N` congruent to `x + c` modulo `p`, the inputs whose image meets `B` are at most the
values below `N` meeting `B`. -/
theorem card_shift_le {p N : Nat} (G B : Nat → Prop) [DecidablePred G] [DecidablePred B]
    (g : Nat → Nat) (c : ZMod p) (hg : ∀ x < p, G x → (g x : ZMod p) = x + c)
    (hN : ∀ x < p, G x → g x < N) :
    ((range p).filter (fun x ↦ G x ∧ B (g x))).card ≤ ((range N).filter B).card := by
  refine card_le_card_of_injOn g (fun x hx ↦ ?_) (fun a ha b hb h ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_range] at hx
    simp only [mem_coe, mem_filter, mem_range]
    exact ⟨hN x hx.1 hx.2.1, hx.2.2⟩
  · simp only [mem_coe, mem_filter, mem_range] at ha hb
    have e := hg a ha.1 ha.2.1
    rw [show g a = g b from h, hg b hb.1 hb.2.1, add_left_inj] at e
    have := congrArg ZMod.val e
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha.1,
      Nat.mod_eq_of_lt hb.1, eq_comm] at this

/-- `¬(P ∧ Q)` splits into `¬P` and `P ∧ ¬Q`. -/
theorem card_not_and_le {α : Type*} [DecidableEq α] (s : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (s.filter (fun x ↦ ¬ (P x ∧ Q x))).card ≤
      (s.filter (fun x ↦ ¬ P x)).card + (s.filter (fun x ↦ P x ∧ ¬ Q x)).card := by
  refine (card_le_card fun x hx ↦ ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_union] at hx ⊢
  by_cases hp : P x
  · exact Or.inr ⟨hx.1, hp, fun hq ↦ hx.2 ⟨hp, hq⟩⟩
  · exact Or.inl ⟨hx.1, hp⟩

/-! ## Runs of steps that shift the target -/

/-- **A step of a run on a target**: a map of the targets below `N` and its condition.  Under the
condition the step adds a constant modulo `p` and stays below `N`; the condition fails on at most
`bad` targets below `N`. -/
structure Step (p N : Nat) where
  val : Nat → Nat
  ok : Nat → Prop
  shift : ZMod p
  bad : Nat
  hval : ∀ V < N, ok V → (val V : ZMod p) = V + shift
  hlt : ∀ V < N, ok V → val V < N
  hbad : ∀ [DecidablePred ok], ((range N).filter (fun V ↦ ¬ ok V)).card ≤ bad

/-- The target after a run of steps. -/
def runVal {p N : Nat} : List (Step p N) → Nat → Nat
  | [], V => V
  | s :: L, V => runVal L (s.val V)

/-- Every step of a run meets its condition, each on the target the steps before leave. -/
def RunOk {p N : Nat} : List (Step p N) → Nat → Prop
  | [], _ => True
  | s :: L, V => s.ok V ∧ RunOk L (s.val V)

theorem runVal_append {p N : Nat} (L1 L2 : List (Step p N)) (V : Nat) :
    runVal (L1 ++ L2) V = runVal L2 (runVal L1 V) := by
  induction L1 generalizing V with
  | nil => rfl
  | cons s L ih => exact ih _

theorem runOk_append {p N : Nat} (L1 L2 : List (Step p N)) (V : Nat) :
    RunOk (L1 ++ L2) V ↔ RunOk L1 V ∧ RunOk L2 (runVal L1 V) := by
  induction L1 generalizing V with
  | nil => simp [RunOk, runVal]
  | cons s L ih =>
    show s.ok V ∧ RunOk (L ++ L2) (s.val V) ↔ (s.ok V ∧ RunOk L (s.val V)) ∧ _
    rw [ih]; simp only [runVal, and_assoc]

open scoped Classical in
/-- **A run fails on at most the sum of its steps' counts**: over the inputs `x < p` meeting `G`,
started at `g x`, a value below `N` congruent to `x + c` modulo `p`, the run fails for at most
`Σ bad` inputs.  Each step's failing inputs are counted on the targets it reads, which the steps
before send injectively (`card_shift_le`). -/
theorem card_run {p N : Nat} (L : List (Step p N)) :
    ∀ (G : Nat → Prop) (g : Nat → Nat) (c : ZMod p),
      (∀ x < p, G x → (g x : ZMod p) = x + c) → (∀ x < p, G x → g x < N) →
      ((range p).filter (fun x ↦ G x ∧ ¬ RunOk L (g x))).card ≤ (L.map Step.bad).sum := by
  induction L with
  | nil => intro G g c _ _; simp [RunOk]
  | cons s L ih =>
    intro G g c hg hN
    have hsplit : (range p).filter (fun x ↦ G x ∧ ¬ RunOk (s :: L) (g x)) ⊆
        (range p).filter (fun x ↦ G x ∧ ¬ s.ok (g x)) ∪
          (range p).filter (fun x ↦ (G x ∧ s.ok (g x)) ∧ ¬ RunOk L (s.val (g x))) := by
      intro x hx
      simp only [mem_filter, mem_union, RunOk, not_and_or] at hx ⊢
      rcases hx with ⟨hx, hG, h | h⟩
      · exact Or.inl ⟨hx, hG, h⟩
      · by_cases hs : s.ok (g x)
        · exact Or.inr ⟨hx, ⟨hG, hs⟩, h⟩
        · exact Or.inl ⟨hx, hG, hs⟩
    refine (card_le_card hsplit).trans ((card_union_le _ _).trans ?_)
    rw [List.map_cons, List.sum_cons]
    refine Nat.add_le_add ((card_shift_le G (fun V ↦ ¬ s.ok V) g c hg hN).trans s.hbad) ?_
    have h := ih (fun x ↦ G x ∧ s.ok (g x)) (fun x ↦ s.val (g x)) (c + s.shift)
      (fun x hx h ↦ by rw [s.hval _ (hN x hx h.1) h.2, hg x hx h.1, add_assoc])
      (fun x hx h ↦ s.hlt _ (hN x hx h.1) h.2)
    beta_reduce at h
    convert h using 3

end FormalRV.Audit.IonQ.Failure
