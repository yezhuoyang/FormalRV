import FormalRV.Shor.Witness.Certificates
import Mathlib.FieldTheory.Finite.Basic
import FormalRV.Verifier.ProofGate

/-! # Residue-system witnesses: distinct primes, coprime products, discrete logarithms

**Distinct primes.** A residue system's primes are certified in ascending order, chunk by chunk:
`segB lo l hi` checks that the chunk `l` increases strictly from above `lo` to at most `hi`
(`seg_of_segB`), and consecutive segments concatenate (`Seg.append`), so the whole list is
pairwise increasing without a kernel walk over all of it.

**Coprime products.** That a long product `cs.prod` is coprime to every row of a table is checked one factor
at a time against the rows' product reduced by that factor (`coprime_prod_of_gcd_mod`), so the kernel only
takes gcds of numbers of a factor's size.

**Discrete logarithms.**
A windowed residue-number exponentiation looks up, for each residue-system prime `p` and each
window product `x`, a discrete logarithm `e` with `g^e ≡ x (mod p)`, `g` the prime's certified
primitive root (`TrialLucas.lucas2_spec`). Such an `e < p - 1` exists whenever `p ∤ x`
(`exists_log`); an instance's table picks one by `Classical.choose` (`RSA2048Residue.Logs`). -/

namespace FormalRV.Shor.Witness

/-- Every entry exceeds `lo` and the list is strictly increasing. -/
def incAbove : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, a :: l => decide (lo < a) && incAbove a l

theorem incAbove_spec : ∀ (l : List ℕ) (lo : ℕ), incAbove lo l = true →
    (∀ a ∈ l, lo < a) ∧ l.Pairwise (· < ·)
  | [], _, _ => ⟨by simp, List.Pairwise.nil⟩
  | a :: l, lo, h => by
    simp only [incAbove, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := incAbove_spec l a h.2
    refine ⟨fun b hb => ?_, List.Pairwise.cons h1 h2⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact h.1.trans (h1 b hb)

/-- A strictly increasing list with every entry in `(lo, hi]`. -/
def Seg (lo : ℕ) (l : List ℕ) (hi : ℕ) : Prop :=
  lo ≤ hi ∧ (∀ a ∈ l, lo < a ∧ a ≤ hi) ∧ l.Pairwise (· < ·)

/-- The Boolean check of `Seg`. -/
def segB (lo : ℕ) (l : List ℕ) (hi : ℕ) : Bool :=
  decide (lo ≤ hi) && incAbove lo l && l.all (fun a => decide (a ≤ hi))

theorem seg_of_segB {lo hi : ℕ} {l : List ℕ} (h : segB lo l hi = true) : Seg lo l hi := by
  simp only [segB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨h4, h5⟩ := incAbove_spec l lo h2
  exact ⟨h1, fun a ha => ⟨h4 a ha, h3 a ha⟩, h5⟩

/-- Consecutive segments concatenate. -/
theorem Seg.append {lo mid hi : ℕ} {l1 l2 : List ℕ} (h1 : Seg lo l1 mid) (h2 : Seg mid l2 hi) :
    Seg lo (l1 ++ l2) hi := by
  refine ⟨h1.1.trans h2.1, fun a ha => ?_, List.pairwise_append.mpr
    ⟨h1.2.2, h2.2.2, fun a ha b hb => (h1.2.1 a ha).2.trans_lt (h2.2.1 b hb).1⟩⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact ⟨(h1.2.1 a ha).1, (h1.2.1 a ha).2.trans h2.1⟩
  · exact ⟨lt_of_le_of_lt h1.1 (h2.2.1 a ha).1, (h2.2.1 a ha).2⟩

/-- A product is coprime to every row, if each of its factors is coprime to the rows' product reduced by it. -/
theorem coprime_prod_of_gcd_mod {cs rows : List ℕ}
    (h : cs.all (fun c => Nat.gcd c (rows.prod % c) == 1) = true) {r : ℕ} (hr : r ∈ rows) :
    Nat.Coprime cs.prod r := by
  rw [Nat.coprime_list_prod_left_iff]
  intro c hc
  have h1 := List.all_eq_true.mp h c hc
  rw [beq_iff_eq, Nat.gcd_comm, ← Nat.gcd_rec] at h1
  exact Nat.Coprime.coprime_dvd_right (List.dvd_prod hr) h1

/-- Discrete logs mod a prime with a primitive root. -/
theorem exists_log {p g x : ℕ} (hp : p.Prime) (hg : orderOf (g : ZMod p) = p - 1)
    (hx : x % p ≠ 0) : ∃ e < p - 1, g ^ e % p = x % p := by
  have := Fact.mk hp
  have hp2 := hp.two_le
  have hg0 : (g : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, orderOf_eq_zero_iff'.mpr] at hg
    · omega
    · intro n hn; rw [zero_pow (by omega)]; exact zero_ne_one
  have hx0 : (x : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => hx (Nat.mod_eq_zero_of_dvd h)
  set ug := Units.mk0 (g : ZMod p) hg0
  set ux := Units.mk0 (x : ZMod p) hx0
  have hord : orderOf ug = p - 1 := by
    rw [← orderOf_units]; simpa [ug] using hg
  have hinj : Set.InjOn (fun e : ℕ => ug ^ e) (Finset.range (p - 1) : Set ℕ) := by
    intro a ha b hb hab
    exact pow_injOn_Iio_orderOf (x := ug) (by rw [hord]; simpa using ha)
      (by rw [hord]; simpa using hb) hab
  have hcard : ((Finset.range (p - 1)).image (fun e : ℕ => ug ^ e)).card =
      Fintype.card (ZMod p)ˣ := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, ZMod.card_units]
  have huniv := Finset.eq_univ_of_card _ hcard
  obtain ⟨e, he, hpow⟩ := Finset.mem_image.mp (huniv ▸ Finset.mem_univ ux)
  refine ⟨e, Finset.mem_range.mp he, ?_⟩
  have h1 : ((g ^ e : ℕ) : ZMod p) = (x : ZMod p) := by
    have := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hpow
    simpa [ug, ux] using this
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1

#verify_clean incAbove_spec
#verify_clean seg_of_segB
#verify_clean Seg.append
#verify_clean coprime_prod_of_gcd_mod
#verify_clean exists_log

end FormalRV.Shor.Witness
