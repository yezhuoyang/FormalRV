/-
  FormalRV.Arithmetic.PowerProductLookup.ANF
  ==============================================================================
  GENERIC algebraic-normal-form (Reed-Muller / GF(2) Möbius) machinery for the
  split power-product lookup — paper-INDEPENDENT, in the Arithmetic layer.  The
  Gidney-2025 audit modules instantiate these; no paper-specific content here.

  Core fact: the GF(2) zeta / ANF transform `s ↦ XOR_{t ⊆ s} T t` is INVOLUTIVE,
  so XORing the transformed values over `s ⊆ a` recovers `T a` (`anf_eval`).  The
  Boolean-wire form (`anf_eval_bit_bool`) plus the layout-parametric address
  encoding (`wireSubsetAt`, connected to the repository's real `decodeReg` via
  `natAddr_wireSubsetAt`) give the split lookup's evaluation identity in the form a
  circuit's output wire needs: XOR-folding the enabled monomials' ANF coefficients
  yields `(T (decodeReg addr w f)).testBit j` (`anf_eval_decodeReg`).

  Reuses `FormalRV.BQAlgo.decodeReg` (Arithmetic/Adder.lean); no competing decoder.
  No `sorry`/`admit`/`native_decide`/new axiom.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import FormalRV.Arithmetic.Adder
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.PowerProductLookup

open Finset FormalRV.BQAlgo

/-- `xor` on `Bool` is commutative — needed LOCALLY for `Finset.fold xor` (not a global instance). -/
local instance : Std.Commutative (xor : Bool → Bool → Bool) := ⟨Bool.xor_comm⟩
/-- `xor` on `Bool` is associative — needed LOCALLY for `Finset.fold xor`. -/
local instance : Std.Associative (xor : Bool → Bool → Bool) := ⟨Bool.xor_assoc⟩

/-! ## §1.  The GF(2) ANF / Möbius involution. -/

/-- The interval `{s : t ⊆ s ⊆ a}` in the Boolean lattice on `Fin w` has `2^{|a\t|}` elements
    (via `s ↦ s \ t` onto the powerset of `a \ t`) — even unless `t = a`.  The heart of the
    involution. -/
theorem interval_card {w : ℕ} (a t : Finset (Fin w)) (hta : t ⊆ a) :
    (a.powerset.filter (fun s => t ⊆ s)).card = 2 ^ (a \ t).card := by
  rw [← Finset.card_powerset (a \ t)]
  apply Finset.card_bij (fun s _ => s \ t)
  · intro s hs; simp only [Finset.mem_powerset, Finset.mem_filter] at *
    exact Finset.sdiff_subset_sdiff hs.1 (le_refl t)
  · intro s1 h1 s2 h2 he; simp only [Finset.mem_powerset, Finset.mem_filter] at h1 h2
    have e1 : s1 = (s1 \ t) ∪ t := by rw [Finset.sdiff_union_of_subset h1.2]
    have e2 : s2 = (s2 \ t) ∪ t := by rw [Finset.sdiff_union_of_subset h2.2]
    rw [e1, e2, he]
  · intro u hu; simp only [Finset.mem_powerset] at hu
    refine ⟨u ∪ t, ?_, ?_⟩
    · simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨Finset.union_subset (hu.trans Finset.sdiff_subset) hta, Finset.subset_union_right⟩
    · rw [Finset.union_sdiff_right]
      exact Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_left hu Finset.sdiff_disjoint)

/-- **★★ THE ANF / MÖBIUS EVALUATION IDENTITY.**  The GF(2) zeta transform is involutive:
    `∑_{s ⊆ a} ∑_{t ⊆ s} T t = T a`.  I.e. the ANF coefficients reconstruct the table. -/
theorem anf_eval {w : ℕ} (T : Finset (Fin w) → ZMod 2) (a : Finset (Fin w)) :
    ∑ s ∈ a.powerset, ∑ t ∈ s.powerset, T t = T a := by
  have conv : ∀ s ∈ a.powerset, ∑ t ∈ s.powerset, T t
      = ∑ t ∈ a.powerset, (if t ⊆ s then T t else 0) := by
    intro s hs; rw [Finset.mem_powerset] at hs
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => ⟨h.trans hs, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl conv, Finset.sum_comm]
  have step2 : ∀ t ∈ a.powerset, ∑ s ∈ a.powerset, (if t ⊆ s then T t else 0)
      = T t * ((a.powerset.filter (fun s => t ⊆ s)).card : ZMod 2) := by
    intro t _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl step2, Finset.sum_eq_single a]
  · rw [interval_card a a (le_refl a), Finset.sdiff_self, Finset.card_empty, pow_zero,
        Nat.cast_one, mul_one]
  · intro t ht hta
    rw [Finset.mem_powerset] at ht
    rw [interval_card a t ht]
    have hne : (a \ t).card ≠ 0 := by
      rw [Ne, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      exact fun h => hta (Finset.Subset.antisymm ht h)
    rw [Nat.cast_pow, show ((2 : ℕ) : ZMod 2) = 0 from by decide, zero_pow hne, mul_zero]
  · intro h; exact absurd (Finset.mem_powerset.mpr (le_refl a)) h

/-- Per-output-bit `ZMod 2` form of `anf_eval` (helper — not yet the wire form). -/
theorem anf_eval_bit {w : ℕ} (tbl : Finset (Fin w) → ℕ) (j : ℕ) (a : Finset (Fin w)) :
    ∑ mask ∈ a.powerset, ∑ sub ∈ mask.powerset,
        (if (tbl sub).testBit j then (1 : ZMod 2) else 0)
      = (if (tbl a).testBit j then (1 : ZMod 2) else 0) :=
  anf_eval (fun s => if (tbl s).testBit j then (1 : ZMod 2) else 0) a

/-! ## §2.  Adapters to the circuit's Bool wires. -/

/-- The `ZMod 2` sum of indicator bits equals `if (Bool XOR-fold) then 1 else 0`.  Bridges the
    `ZMod 2` `anf_eval` to the `Bool.xor` a circuit performs on a wire. -/
theorem zmod2_sum_eq_xorFold {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → Bool) :
    (∑ i ∈ S, (if g i then (1 : ZMod 2) else 0)) = (if S.fold xor false g then (1 : ZMod 2) else 0) := by
  induction S using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.fold_insert hx, ih]
      cases g x <;> cases (s.fold xor false g) <;> decide

/-- The indicator `Bool → ZMod 2` is injective. -/
theorem indicator_inj (b1 b2 : Bool)
    (h : (if b1 then (1 : ZMod 2) else 0) = (if b2 then (1 : ZMod 2) else 0)) : b1 = b2 := by
  cases b1 <;> cases b2 <;> simp_all

/-- **★ BOOL-VALUED ANF EVALUATION (the output-wire form).**  XOR-folding the ANF coefficients of
    all monomials `mask ⊆ a` yields `(tbl a).testBit j`. -/
theorem anf_eval_bit_bool {w : ℕ} (tbl : Finset (Fin w) → ℕ) (j : ℕ) (a : Finset (Fin w)) :
    a.powerset.fold xor false
        (fun mask => mask.powerset.fold xor false (fun sub => (tbl sub).testBit j))
      = (tbl a).testBit j := by
  apply indicator_inj
  rw [← zmod2_sum_eq_xorFold]
  have step : ∀ mask ∈ a.powerset,
      (if mask.powerset.fold xor false (fun sub => (tbl sub).testBit j) then (1 : ZMod 2) else 0)
        = ∑ sub ∈ mask.powerset, (if (tbl sub).testBit j then (1 : ZMod 2) else 0) := by
    intro mask _; rw [zmod2_sum_eq_xorFold]
  rw [Finset.sum_congr rfl step]
  exact anf_eval (fun s => if (tbl s).testBit j then (1 : ZMod 2) else 0) a

/-! ## §3.  Layout-parametric address encoding, connected to the real `decodeReg`. -/

/-- The ON address wires of `f` (at layout `addr`) as a `Finset (Fin w)`. -/
def wireSubsetAt (addr : Nat → Nat) (w : Nat) (f : Nat → Bool) : Finset (Fin w) :=
  Finset.univ.filter (fun i => f (addr i))

theorem mem_wireSubsetAt (addr : Nat → Nat) (w : Nat) (f : Nat → Bool) (i : Fin w) :
    i ∈ wireSubsetAt addr w f ↔ f (addr i) := by simp [wireSubsetAt]

/-- The natural address VALUE of a monomial/subset, `∑ i∈s, 2^i`. -/
def natAddr {w : ℕ} (s : Finset (Fin w)) : ℕ := ∑ i ∈ s, 2 ^ (i : ℕ)

/-- `decodeReg` (the repository's real address decoder) written as a `Finset.range` sum. -/
theorem decodeReg_eq_sum (addr : Nat → Nat) (w : Nat) (f : Nat → Bool) :
    decodeReg addr w f = ∑ i ∈ Finset.range w, (if f (addr i) then 2 ^ i else 0) := by
  unfold decodeReg
  induction w with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          Finset.sum_range_succ]

/-- **★ BRIDGE — the `Finset` address value IS the repository's `decodeReg`.**  So the ANF machinery
    (over `Finset (Fin w)`) speaks about the SAME `Nat` address the real circuit decodes; no competing
    decoder. -/
theorem natAddr_wireSubsetAt (addr : Nat → Nat) (w : Nat) (f : Nat → Bool) :
    natAddr (wireSubsetAt addr w f) = decodeReg addr w f := by
  unfold natAddr wireSubsetAt
  rw [Finset.sum_filter, decodeReg_eq_sum,
      Fin.sum_univ_eq_sum_range (fun n => if f (addr n) then 2 ^ n else 0) w]

/-- **★★ THE EVALUATION IDENTITY IN THE CIRCUIT'S FORM.**  For a `Nat`-indexed table `T`, layout `addr`,
    and address wires `f`, XOR-folding the enabled monomials' ANF coefficients yields exactly
    `(T (decodeReg addr w f)).testBit j` — a table indexed by the REAL decoded address, not an abstract
    `Finset`.  This is the identity the split-lookup channel theorem consumes. -/
theorem anf_eval_decodeReg (T : Nat → Nat) (j : Nat) (addr : Nat → Nat) (w : Nat) (f : Nat → Bool) :
    (wireSubsetAt addr w f).powerset.fold xor false
        (fun mask => mask.powerset.fold xor false (fun sub => (T (natAddr sub)).testBit j))
      = (T (decodeReg addr w f)).testBit j := by
  rw [anf_eval_bit_bool (fun s => T (natAddr s)) j (wireSubsetAt addr w f), natAddr_wireSubsetAt]

end FormalRV.Arithmetic.PowerProductLookup

/-!
  ## ANTI-CHEAT GATE — every public ANF theorem is axiom-clean (⊆ {propext, Classical.choice, Quot.sound}).
-/
#verify_clean FormalRV.Arithmetic.PowerProductLookup.interval_card
#verify_clean FormalRV.Arithmetic.PowerProductLookup.anf_eval
#verify_clean FormalRV.Arithmetic.PowerProductLookup.anf_eval_bit
#verify_clean FormalRV.Arithmetic.PowerProductLookup.zmod2_sum_eq_xorFold
#verify_clean FormalRV.Arithmetic.PowerProductLookup.indicator_inj
#verify_clean FormalRV.Arithmetic.PowerProductLookup.anf_eval_bit_bool
#verify_clean FormalRV.Arithmetic.PowerProductLookup.mem_wireSubsetAt
#verify_clean FormalRV.Arithmetic.PowerProductLookup.decodeReg_eq_sum
#verify_clean FormalRV.Arithmetic.PowerProductLookup.natAddr_wireSubsetAt
#verify_clean FormalRV.Arithmetic.PowerProductLookup.anf_eval_decodeReg
