/-
  FormalRV.Shor.CFS.GatherExp — the GAP-1 layout reconciliation gate.

  `combineExp` (CombineExp.lean) writes the combined exponent `E = x + d·y` into a Cuccaro TARGET
  register: bit `k` of `E` lands at wire `rBase + 2k + 1` (INTERLEAVED; carry at `rBase+2k`, read at
  `rBase+2k+2`), for `k < M`.  But `coherentResidueVec` reads its exponent bit `k` at the CONTIGUOUS
  wire `dimBase + k` (`dimBase = gidney25Dim accBits w bits numWin numP`), for `k < M`.

  `gatherExp` is the reversible permutation gate that reconciles the two layouts: applied AFTER
  `combineExp`, it SWAPS wire pairs `(dimBase+k, rBase+2k+1)` for each `k < M`, moving `E`'s bits to
  exactly where `coherentResidueVec` reads them.  With `dimBase + M < rBase` the two wire regions are
  disjoint, so the `M` swaps act on pairwise-disjoint pairs — `gatherExp` is a product of `M` disjoint
  transpositions, hence a reversible permutation and its own inverse.

  No `sorry`/`admit`/`native_decide`/`axiom`.
-/
import FormalRV.Shor.CFS.CombineExp
import FormalRV.Shor.CFS.CoherentSelect
import FormalRV.Shor.WindowedModNShor
import FormalRV.Shor.GidneyInPlace.Gate.Def.GateReversible

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.BQAlgo.WindowedModNShor (wellTyped_foldl_seq_range)

/-! ## §1. The wire-swap primitive `SWAP` and its complete semantics. -/

/-- **Wire swap.** `SWAP a b := (CX a b);(CX b a);(CX a b)` exchanges the boolean values at wires `a`
    and `b` (the standard 3-CNOT swap) — a reversible permutation gate. -/
def SWAP (a b : Nat) : Gate := Gate.seq (Gate.CX a b) (Gate.seq (Gate.CX b a) (Gate.CX a b))

/-- **Full pointwise characterization of `SWAP`** (`a ≠ b`): at `a` reads the old `f b`, at `b` reads
    the old `f a`, everywhere else unchanged. -/
theorem swap_apply (a b : Nat) (hab : a ≠ b) (f : Nat → Bool) (q : Nat) :
    Gate.applyNat (SWAP a b) f q = (if q = a then f b else if q = b then f a else f q) := by
  simp only [SWAP, Gate.applyNat_seq, Gate.applyNat_CX]
  set g1 := update f b (xor (f b) (f a)) with hg1
  have hg1a : g1 a = f a := by rw [hg1]; exact update_neq f b a _ hab
  have hg1b : g1 b = xor (f b) (f a) := by rw [hg1]; exact update_eq f b _
  by_cases hqa : q = a
  · subst hqa
    rw [if_pos rfl]; rw [update_neq _ b q _ hab]; rw [update_eq]; rw [hg1a, hg1b]
    cases f q <;> cases f b <;> rfl
  · by_cases hqb : q = b
    · subst hqb
      rw [if_neg hqa, if_pos rfl]; rw [update_eq]; rw [update_neq _ a q _ hqa]; rw [update_eq]
      rw [hg1a, hg1b]; cases f a <;> cases f q <;> rfl
    · rw [if_neg hqa, if_neg hqb]; rw [update_neq _ b q _ hqb]; rw [update_neq _ a q _ hqa]
      rw [hg1]; rw [update_neq _ b q _ hqb]

/-- `SWAP a b` at wire `a` reads the old value of `b`. -/
theorem swap_at_a (a b : Nat) (hab : a ≠ b) (f : Nat → Bool) :
    Gate.applyNat (SWAP a b) f a = f b := by rw [swap_apply a b hab f a, if_pos rfl]

/-- `SWAP a b` at wire `b` reads the old value of `a`. -/
theorem swap_at_b (a b : Nat) (hab : a ≠ b) (f : Nat → Bool) :
    Gate.applyNat (SWAP a b) f b = f a := by
  rw [swap_apply a b hab f b, if_neg (Ne.symm hab), if_pos rfl]

/-- `SWAP a b` fixes every wire other than `a` and `b`. -/
theorem swap_at_other (a b : Nat) (hab : a ≠ b) (f : Nat → Bool) (q : Nat)
    (hqa : q ≠ a) (hqb : q ≠ b) :
    Gate.applyNat (SWAP a b) f q = f q := by
  rw [swap_apply a b hab f q, if_neg hqa, if_neg hqb]

/-- **`SWAP` is self-inverse.** -/
theorem swap_involution (a b : Nat) (hab : a ≠ b) (f : Nat → Bool) :
    Gate.applyNat (SWAP a b) (Gate.applyNat (SWAP a b) f) = f := by
  funext q
  rw [swap_apply a b hab (Gate.applyNat (SWAP a b) f) q]
  by_cases hqa : q = a
  · rw [if_pos hqa, swap_apply a b hab f b, if_neg (Ne.symm hab), if_pos rfl, ← hqa]
  · by_cases hqb : q = b
    · rw [if_neg hqa, if_pos hqb, swap_apply a b hab f a, if_pos rfl, ← hqb]
    · rw [if_neg hqa, if_neg hqb, swap_apply a b hab f q, if_neg hqa, if_neg hqb]

/-- `SWAP a b` is well-typed at `dim` when both wires are in range and distinct. -/
theorem swap_wellTyped (a b dim : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) :
    Gate.WellTyped dim (SWAP a b) :=
  ⟨⟨ha, hb, hab⟩, ⟨hb, ha, Ne.symm hab⟩, ⟨ha, hb, hab⟩⟩

/-! ## §2. The gather gate `gatherExp`.

`combineExp` writes `E`'s bit `k` to the Cuccaro TARGET wire `rBase+2k+1` (interleaved), while
`coherentResidueVec` reads exponent bit `k` at the CONTIGUOUS wire `dimBase+k`
(`dimBase = gidney25Dim…`).  `gatherExp` folds `SWAP (dimBase+k) (rBase+2k+1)` over `k<M`.  With
`dimBase+M < rBase` the two wire regions are disjoint, so the `M` swaps are on pairwise-disjoint
pairs (a product of `M` disjoint transpositions). -/

/-- **The gather gate.** Fold `SWAP (dimBase+k) (rBase+2k+1)` over `k<M`. -/
def gatherExp (M rBase dimBase : Nat) : Gate :=
  (List.range M).foldl
    (fun G k => Gate.seq G (SWAP (dimBase + k) (rBase + 2 * k + 1))) Gate.I

/-- Push `applyNat` through the `gatherExp` `seq`-fold (yields a foldl over states). -/
theorem applyNat_gatherExp (M rBase dimBase : Nat) (f : Nat → Bool) :
    Gate.applyNat (gatherExp M rBase dimBase) f
      = (List.range M).foldl
          (fun st k => Gate.applyNat (SWAP (dimBase + k) (rBase + 2 * k + 1)) st) f := by
  unfold gatherExp
  rw [applyNat_foldl_seq (fun k => SWAP (dimBase + k) (rBase + 2 * k + 1)) (List.range M) Gate.I f]
  simp only [Gate.applyNat_I]

/-! ### §2.1 Fold invariants (arbitrary index list). -/

/-- With `dimBase + M < rBase`, the swap pair for `k < M` is internally distinct. -/
theorem swap_pair_ne (M rBase dimBase k : Nat) (hdisj : dimBase + M < rBase) (hk : k < M) :
    dimBase + k ≠ rBase + 2 * k + 1 := by omega

/-- **The gather fold fixes any wire outside every swap pair** in the index list `L`. -/
theorem gatherFold_outside (M rBase dimBase : Nat) (hdisj : dimBase + M < rBase) :
    ∀ (L : List Nat), (∀ k ∈ L, k < M) → ∀ (f : Nat → Bool) (q : Nat),
      (∀ k ∈ L, q ≠ dimBase + k ∧ q ≠ rBase + 2 * k + 1) →
      L.foldl (fun st k => Gate.applyNat (SWAP (dimBase + k) (rBase + 2 * k + 1)) st) f q = f q := by
  intro L
  induction L with
  | nil => intro _ f q _; rfl
  | cons k₀ L' ih =>
    intro hbound f q hq
    simp only [List.foldl_cons]
    have hk₀ : k₀ < M := hbound k₀ List.mem_cons_self
    have hpair := swap_pair_ne M rBase dimBase k₀ hdisj hk₀
    have hqhead := hq k₀ List.mem_cons_self
    rw [ih (fun k hk => hbound k (List.mem_cons_of_mem k₀ hk))
        (Gate.applyNat (SWAP (dimBase + k₀) (rBase + 2 * k₀ + 1)) f) q
        (fun k hk => hq k (List.mem_cons_of_mem k₀ hk))]
    exact swap_at_other _ _ hpair f q hqhead.1 hqhead.2

/-- **The gather fold reads `E`'s bit at the contiguous slot.** For `k₀ ∈ L` (Nodup), the folded
    state at `dimBase+k₀` equals `f (rBase+2k₀+1)` — the interleaved slot where `combineExp` wrote
    `E`'s bit `k₀`. -/
theorem gatherFold_at_dimBase (M rBase dimBase : Nat) (hdisj : dimBase + M < rBase) :
    ∀ (L : List Nat), (∀ k ∈ L, k < M) → L.Nodup → ∀ (f : Nat → Bool) (k₀ : Nat),
      k₀ ∈ L →
      L.foldl (fun st k => Gate.applyNat (SWAP (dimBase + k) (rBase + 2 * k + 1)) st)
        f (dimBase + k₀) = f (rBase + 2 * k₀ + 1) := by
  intro L
  induction L with
  | nil => intro _ _ f k₀ hmem; exact absurd hmem List.not_mem_nil
  | cons kh L' ih =>
    intro hbound hnodup f k₀ hmem
    simp only [List.foldl_cons]
    have hkh : kh < M := hbound kh List.mem_cons_self
    have hpairh := swap_pair_ne M rBase dimBase kh hdisj hkh
    rw [List.nodup_cons] at hnodup
    obtain ⟨hkh_notin, hnodup'⟩ := hnodup
    have hk₀M : k₀ < M := hbound k₀ hmem
    by_cases hcase : k₀ = kh
    · subst hcase
      rw [gatherFold_outside M rBase dimBase hdisj L'
          (fun k hk => hbound k (List.mem_cons_of_mem k₀ hk))
          (Gate.applyNat (SWAP (dimBase + k₀) (rBase + 2 * k₀ + 1)) f) (dimBase + k₀)
          (fun k hk => by
            have hne : k ≠ k₀ := fun h => hkh_notin (h ▸ hk)
            have hkM : k < M := hbound k (List.mem_cons_of_mem k₀ hk)
            exact ⟨by omega, by omega⟩)]
      exact swap_at_a _ _ hpairh f
    · have hmem' : k₀ ∈ L' := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h hcase
        · exact h
      rw [ih (fun k hk => hbound k (List.mem_cons_of_mem kh hk)) hnodup'
        (Gate.applyNat (SWAP (dimBase + kh) (rBase + 2 * kh + 1)) f) k₀ hmem']
      have hne1 : rBase + 2 * k₀ + 1 ≠ dimBase + kh := by omega
      have hne2 : rBase + 2 * k₀ + 1 ≠ rBase + 2 * kh + 1 := by
        have : k₀ ≠ kh := hcase; omega
      exact swap_at_other _ _ hpairh f (rBase + 2 * k₀ + 1) hne1 hne2

/-- **The gather fold deposits the contiguous value at the interleaved slot.** For `k₀ ∈ L` (Nodup),
    the folded state at `rBase+2k₀+1` equals `f (dimBase+k₀)`. -/
theorem gatherFold_at_rBase (M rBase dimBase : Nat) (hdisj : dimBase + M < rBase) :
    ∀ (L : List Nat), (∀ k ∈ L, k < M) → L.Nodup → ∀ (f : Nat → Bool) (k₀ : Nat),
      k₀ ∈ L →
      L.foldl (fun st k => Gate.applyNat (SWAP (dimBase + k) (rBase + 2 * k + 1)) st)
        f (rBase + 2 * k₀ + 1) = f (dimBase + k₀) := by
  intro L
  induction L with
  | nil => intro _ _ f k₀ hmem; exact absurd hmem List.not_mem_nil
  | cons kh L' ih =>
    intro hbound hnodup f k₀ hmem
    simp only [List.foldl_cons]
    have hkh : kh < M := hbound kh List.mem_cons_self
    have hpairh := swap_pair_ne M rBase dimBase kh hdisj hkh
    rw [List.nodup_cons] at hnodup
    obtain ⟨hkh_notin, hnodup'⟩ := hnodup
    have hk₀M : k₀ < M := hbound k₀ hmem
    by_cases hcase : k₀ = kh
    · subst hcase
      rw [gatherFold_outside M rBase dimBase hdisj L'
          (fun k hk => hbound k (List.mem_cons_of_mem k₀ hk))
          (Gate.applyNat (SWAP (dimBase + k₀) (rBase + 2 * k₀ + 1)) f) (rBase + 2 * k₀ + 1)
          (fun k hk => by
            have hne : k ≠ k₀ := fun h => hkh_notin (h ▸ hk)
            have hkM : k < M := hbound k (List.mem_cons_of_mem k₀ hk)
            exact ⟨by omega, by omega⟩)]
      exact swap_at_b _ _ hpairh f
    · have hmem' : k₀ ∈ L' := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h hcase
        · exact h
      rw [ih (fun k hk => hbound k (List.mem_cons_of_mem kh hk)) hnodup'
        (Gate.applyNat (SWAP (dimBase + kh) (rBase + 2 * kh + 1)) f) k₀ hmem']
      have hne1 : dimBase + k₀ ≠ dimBase + kh := by
        have : k₀ ≠ kh := hcase; omega
      have hne2 : dimBase + k₀ ≠ rBase + 2 * kh + 1 := by omega
      exact swap_at_other _ _ hpairh f (dimBase + k₀) hne1 hne2

/-! ### §2.2 Top-level `gatherExp` action (over `List.range M`). -/

/-- **`gatherExp` reads `E`'s bit at the contiguous residue-read slot.** At the wire `dimBase+k`
    (`k<M`) — where `coherentResidueVec` reads exponent bit `k` — the state after `gatherExp` equals
    `f (rBase+2k+1)`, the interleaved slot where `combineExp` wrote `E`'s bit `k`. -/
theorem gatherExp_at_dimBase (M rBase dimBase : Nat) (hdisj : dimBase + M < rBase)
    (f : Nat → Bool) (k : Nat) (hk : k < M) :
    Gate.applyNat (gatherExp M rBase dimBase) f (dimBase + k) = f (rBase + 2 * k + 1) := by
  rw [applyNat_gatherExp]
  exact gatherFold_at_dimBase M rBase dimBase hdisj (List.range M)
    (fun j hj => List.mem_range.mp hj) List.nodup_range f k (List.mem_range.mpr hk)

/-- **`gatherExp` deposits the contiguous value at the interleaved slot.** At the wire `rBase+2k+1`
    (`k<M`) the state after `gatherExp` equals `f (dimBase+k)`. -/
theorem gatherExp_at_rBase (M rBase dimBase : Nat) (hdisj : dimBase + M < rBase)
    (f : Nat → Bool) (k : Nat) (hk : k < M) :
    Gate.applyNat (gatherExp M rBase dimBase) f (rBase + 2 * k + 1) = f (dimBase + k) := by
  rw [applyNat_gatherExp]
  exact gatherFold_at_rBase M rBase dimBase hdisj (List.range M)
    (fun j hj => List.mem_range.mp hj) List.nodup_range f k (List.mem_range.mpr hk)

/-- **`gatherExp` fixes every wire outside the two swapped regions.** For `q` distinct from every
    `dimBase+k` and every `rBase+2k+1` (`k<M`), `gatherExp` leaves `q` untouched. -/
theorem gatherExp_outside (M rBase dimBase : Nat) (hdisj : dimBase + M < rBase)
    (f : Nat → Bool) (q : Nat)
    (hq : ∀ k, k < M → q ≠ dimBase + k ∧ q ≠ rBase + 2 * k + 1) :
    Gate.applyNat (gatherExp M rBase dimBase) f q = f q := by
  rw [applyNat_gatherExp]
  exact gatherFold_outside M rBase dimBase hdisj (List.range M)
    (fun j hj => List.mem_range.mp hj) f q (fun k hk => hq k (List.mem_range.mp hk))

/-! ### §2.3 Well-typedness and self-inverse. -/

/-- **`gatherExp` is well-typed** at any `dim` housing both regions, given `dimBase+M < rBase`
    (regions disjoint) and `rBase+2M ≤ dim` (top region in range). -/
theorem gatherExp_wellTyped (M rBase dimBase dim : Nat)
    (hdisj : dimBase + M < rBase) (hdim : rBase + 2 * M ≤ dim) (h0 : 0 < dim) :
    Gate.WellTyped dim (gatherExp M rBase dimBase) := by
  unfold gatherExp
  refine wellTyped_foldl_seq_range _ M dim h0 (fun k _hk => ?_)
  exact swap_wellTyped (dimBase + k) (rBase + 2 * k + 1) dim (by omega) (by omega) (by omega)

/-- **`gatherExp` is self-inverse** (`dimBase+M < rBase`): applying it twice restores the state (it is
    a product of `M` disjoint transpositions). -/
theorem gatherExp_involution (M rBase dimBase : Nat) (hdisj : dimBase + M < rBase)
    (f : Nat → Bool) :
    Gate.applyNat (gatherExp M rBase dimBase) (Gate.applyNat (gatherExp M rBase dimBase) f) = f := by
  funext q
  by_cases hd : ∃ k, k < M ∧ q = dimBase + k
  · obtain ⟨k, hk, rfl⟩ := hd
    rw [gatherExp_at_dimBase M rBase dimBase hdisj _ k hk,
        gatherExp_at_rBase M rBase dimBase hdisj f k hk]
  · by_cases hr : ∃ k, k < M ∧ q = rBase + 2 * k + 1
    · obtain ⟨k, hk, rfl⟩ := hr
      rw [gatherExp_at_rBase M rBase dimBase hdisj _ k hk,
          gatherExp_at_dimBase M rBase dimBase hdisj f k hk]
    · push Not at hd hr
      have hq : ∀ k, k < M → q ≠ dimBase + k ∧ q ≠ rBase + 2 * k + 1 :=
        fun k hkM => ⟨hd k hkM, hr k hkM⟩
      rw [gatherExp_outside M rBase dimBase hdisj _ q hq,
          gatherExp_outside M rBase dimBase hdisj f q hq]

#verify_clean gatherExp_at_dimBase
#verify_clean gatherExp_at_rBase
#verify_clean gatherExp_outside
#verify_clean gatherExp_wellTyped
#verify_clean gatherExp_involution

end FormalRV.CFS

#verify_clean FormalRV.CFS.swap_apply
#verify_clean FormalRV.CFS.swap_at_a
#verify_clean FormalRV.CFS.swap_at_b
#verify_clean FormalRV.CFS.swap_at_other
#verify_clean FormalRV.CFS.swap_involution
#verify_clean FormalRV.CFS.swap_wellTyped
#verify_clean FormalRV.CFS.applyNat_gatherExp
#verify_clean FormalRV.CFS.swap_pair_ne
#verify_clean FormalRV.CFS.gatherFold_outside
#verify_clean FormalRV.CFS.gatherFold_at_dimBase
#verify_clean FormalRV.CFS.gatherFold_at_rBase
