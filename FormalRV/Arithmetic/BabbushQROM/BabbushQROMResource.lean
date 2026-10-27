/-
  FormalRV.Arithmetic.BabbushQROM.BabbushQROMResource
  ────────────────────────────────────────────────────
  Resource accounting + well-typedness for the Babbush QROM read gadget.

  PRIMARY DELIVERABLE:
    `babbushQROMRead_toffoliCount : toffoliCount (babbushQROMRead …) = 2^nAddr − 1`

  The count is INDEPENDENT of the table `T` and of `nWord` — leaf word-copies
  are `CX` (Toffoli-free), so the entire Toffoli budget is the `2^nAddr − 1`
  internal `CCX` split nodes of the shared selection tree.  This is the number
  that welds to GE2021 / babbush2018's paper claim of `2^nAddr` Toffoli.

  The count bridges to `Gate.tcount` via the shared
  `FormalRV.Shor.WindowedCircuit.toffoliCount = tcount / 7` API (anti-cheat: NO
  paper-local counter, NO ℚ formula).
-/
import FormalRV.Arithmetic.BabbushQROM.BabbushQROMDef
import FormalRV.Arithmetic.Windowed.WindowedCircuit
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.BabbushQROM

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Shor.WindowedCircuit (toffoliCount)

/-! ## Closed forms for the two size functions -/

/-- `nodeCount d = 2^d − 1` (internal Toffoli nodes of a depth-`d` tree). -/
theorem nodeCount_eq (d : Nat) : nodeCount d = 2 ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ e ih =>
    show 1 + 2 * nodeCount e = 2 ^ (e + 1) - 1
    rw [ih]; have h : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega

/-- `ancCount d = 2^(d+1) − 2` (select-ancilla wires of a depth-`d` subtree). -/
theorem ancCount_eq (d : Nat) : ancCount d = 2 ^ (d + 1) - 2 := by
  induction d with
  | zero => rfl
  | succ e ih =>
    show 2 + 2 * ancCount e = 2 ^ (e + 1 + 1) - 2
    rw [ih]; have h : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega

/-! ## T-count of the leaf word copy is 0 -/

/-- Every gate in `leafCopyFrom` is `I` or `CX`, so its T-count is 0. -/
theorem tcount_leafCopyFrom (sel : Nat) (word : Nat → Nat) (w : Nat) (k : Nat) :
    tcount (leafCopyFrom sel word w k) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    show tcount (if w.testBit m then
                    seq (leafCopyFrom sel word w m) (Gate.CX sel (word m))
                  else leafCopyFrom sel word w m) = 0
    by_cases hb : w.testBit m
    · rw [if_pos hb]
      show tcount (leafCopyFrom sel word w m) + tcount (Gate.CX sel (word m)) = 0
      rw [ih]; rfl
    · rw [if_neg hb]; exact ih

/-- The full leaf copy has T-count 0. -/
theorem tcount_leafCopy (sel : Nat) (word : Nat → Nat) (nWord w : Nat) :
    tcount (leafCopy sel word nWord w) = 0 :=
  tcount_leafCopyFrom sel word w nWord

/-! ## T-count of the selection tree -/

/-- **The tree's T-count is `7 · nodeCount d`** — one Toffoli (`= 7 T`) per
    internal node, independent of `i`, `base`, `sel`, `v`, `T`, `nWord`. -/
theorem tcount_qromTree (addr word anc : Nat → Nat) (nWord : Nat) (T : Nat → Nat) :
    ∀ (d i base sel v : Nat),
      tcount (qromTree addr word anc nWord T d i base sel v) = 7 * nodeCount d := by
  intro d
  induction d with
  | zero =>
    intro i base sel v
    show tcount (leafCopy sel word nWord (T v)) = 7 * nodeCount 0
    rw [tcount_leafCopy]; rfl
  | succ e ih =>
    intro i base sel v
    show 7 + (0 + (0 + (tcount (qromTree addr word anc nWord T e (i - 1) (base + 2)
                          (anc base) (v + 2 ^ i))
                       + tcount (qromTree addr word anc nWord T e (i - 1)
                          (base + 2 + ancCount e) (anc (base + 1)) v))))
          = 7 * nodeCount (e + 1)
    rw [ih (i - 1) (base + 2) (anc base) (v + 2 ^ i),
        ih (i - 1) (base + 2 + ancCount e) (anc (base + 1)) v]
    show 7 + (0 + (0 + (7 * nodeCount e + 7 * nodeCount e))) = 7 * (1 + 2 * nodeCount e)
    ring

/-! ## PRIMARY DELIVERABLE: the `2^nAddr − 1` Toffoli count -/

/-- The raw T-count of the read: `7 · (2^nAddr − 1)`. -/
theorem tcount_babbushQROMRead (nAddr nWord : Nat) (addr word anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) :
    tcount (babbushQROMRead nAddr nWord addr word anc root T) = 7 * (2 ^ nAddr - 1) := by
  show tcount (qromTree addr word anc nWord T nAddr (nAddr - 1) 0 root 0)
        = 7 * (2 ^ nAddr - 1)
  rw [tcount_qromTree addr word anc nWord T nAddr (nAddr - 1) 0 root 0, nodeCount_eq]

/-- **PRIMARY DELIVERABLE — the Babbush QROM read has `2^nAddr − 1` Toffoli.**
    Bridges to `Gate.tcount` via the shared `toffoliCount = tcount / 7` API
    (`FormalRV.Shor.WindowedCircuit.toffoliCount`).  Independent of `T`,
    `nWord`, and all wire placements: the shared selection tree has exactly
    `2^nAddr − 1` internal `CCX` split nodes; leaf word-copies are `CX`
    (Toffoli-free).  This is the number GE2021 / babbush2018 charge. -/
theorem babbushQROMRead_toffoliCount (nAddr nWord : Nat) (addr word anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) :
    toffoliCount (babbushQROMRead nAddr nWord addr word anc root T) = 2 ^ nAddr - 1 := by
  show tcount (babbushQROMRead nAddr nWord addr word anc root T) / 7 = 2 ^ nAddr - 1
  rw [tcount_babbushQROMRead, Nat.mul_div_cancel_left _ (by norm_num)]

/-! ## Well-typedness

The wire families are laid out so (packaged in `Layout`):
  • `addr`, `word`, `anc`, `root` all map into `[0, dim)`;
  • the `anc` family is INJECTIVE on the used slot range `[0, ancCount nAddr)`;
  • the `anc` range is DISJOINT from the `addr`, `word` ranges and from `root`;
  • `word` is disjoint from `addr` and from `root`.

Under these, every `CCX`/`CX`/leaf-`CX` in the tree is well-typed. -/

/-- Wire-layout validity for the QROM read at dimension `dim`. -/
structure Layout (nAddr nWord dim : Nat) (addr word anc : Nat → Nat) (root : Nat) : Prop where
  hpos      : 0 < dim
  haddr     : ∀ i, i < nAddr → addr i < dim
  hword     : ∀ j, j < nWord → word j < dim
  hanc      : ∀ s, s < ancCount nAddr → anc s < dim
  hroot     : root < dim
  hanc_inj  : ∀ s t, s < ancCount nAddr → t < ancCount nAddr → anc s = anc t → s = t
  hanc_addr : ∀ s i, s < ancCount nAddr → i < nAddr → anc s ≠ addr i
  hanc_word : ∀ s j, s < ancCount nAddr → j < nWord → anc s ≠ word j
  hanc_root : ∀ s, s < ancCount nAddr → anc s ≠ root
  hword_root : ∀ j, j < nWord → word j ≠ root
  hword_addr : ∀ j i, j < nWord → i < nAddr → word j ≠ addr i
  hroot_addr : ∀ i, i < nAddr → root ≠ addr i

/-! ### Leaf well-typedness -/

/-- `leafCopyFrom sel word w k` is well-typed provided `sel < dim`, each targeted
    word wire is `< dim`, and `sel` differs from every targeted word wire. -/
theorem wellTyped_leafCopyFrom (nWord dim sel : Nat) (word : Nat → Nat) (w : Nat)
    (h0 : 0 < dim) (hsel : sel < dim)
    (hword : ∀ j, j < nWord → word j < dim) (hne : ∀ j, j < nWord → sel ≠ word j)
    (k : Nat) (hk : k ≤ nWord) :
    Gate.WellTyped dim (leafCopyFrom sel word w k) := by
  induction k with
  | zero => exact h0
  | succ m ih =>
    have hm : m < nWord := by omega
    show Gate.WellTyped dim (if w.testBit m then
              seq (leafCopyFrom sel word w m) (Gate.CX sel (word m))
            else leafCopyFrom sel word w m)
    by_cases hb : w.testBit m
    · rw [if_pos hb]; exact ⟨ih (by omega), hsel, hword m hm, hne m hm⟩
    · rw [if_neg hb]; exact ih (by omega)

/-! ### Tree well-typedness

Invariant on the current select wire `sel`:
  • `sel < dim`;
  • `sel ≠ word j` for every word wire (leaf `CX`s well-typed);
  • `sel ≠ addr k` for every address bit `k ≤ i` still to split;
  • `sel ≠ anc s` for every ancilla slot `s` in the CURRENT block `[base, …)`.

At the root `sel = root` (disjoint from everything by `Layout`).  Descending,
each child's `sel` is an ancilla slot; injectivity + the disjoint child blocks
re-establish the invariant. -/

/-- The selection subtree `qromTree … d i base sel v` is well-typed. -/
theorem wellTyped_qromTree (nAddr nWord dim : Nat) (addr word anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) (L : Layout nAddr nWord dim addr word anc root) :
    ∀ (d i base sel v : Nat),
      d ≤ nAddr → i < nAddr → d ≤ i + 1 →
      base + ancCount d ≤ ancCount nAddr →
      sel < dim →
      (∀ j, j < nWord → sel ≠ word j) →
      (∀ k, k ≤ i → sel ≠ addr k) →
      (∀ s, base ≤ s → s < base + ancCount d → sel ≠ anc s) →
      Gate.WellTyped dim (qromTree addr word anc nWord T d i base sel v) := by
  intro d
  induction d with
  | zero =>
    intro i base sel v _hd _hi _hdi _hbase hsel hsel_word _hsel_addr _hsel_anc
    show Gate.WellTyped dim (leafCopy sel word nWord (T v))
    exact wellTyped_leafCopyFrom nWord dim sel word (T v) L.hpos hsel L.hword hsel_word
      nWord (le_refl _)
  | succ e ih =>
    intro i base sel v hd hi hdi hbase hsel hsel_word hsel_addr hsel_anc
    -- ancCount (e+1) = 2 + 2 * ancCount e (definitional).
    have hsz : ancCount (e + 1) = 2 + 2 * ancCount e := rfl
    have hce : (0 : Nat) ≤ ancCount e := Nat.zero_le _
    -- Child slots.
    have hc1_used : base < ancCount nAddr := by rw [hsz] at hbase; omega
    have hc0_used : base + 1 < ancCount nAddr := by rw [hsz] at hbase; omega
    -- Wire validity.
    have hAnc_c1 : anc base < dim := L.hanc base hc1_used
    have hAnc_c0 : anc (base + 1) < dim := L.hanc (base + 1) hc0_used
    have haddr_i : addr i < dim := L.haddr i hi
    -- Distinctness.
    have hAnc_c1_ne_c0 : anc base ≠ anc (base + 1) := fun h => by
      have := L.hanc_inj base (base + 1) hc1_used hc0_used h; omega
    have hsel_ne_c1 : sel ≠ anc base := hsel_anc base (le_refl _) (by rw [hsz]; omega)
    have hsel_ne_c0 : sel ≠ anc (base + 1) := hsel_anc (base + 1) (by omega) (by rw [hsz]; omega)
    have hsel_ne_addri : sel ≠ addr i := hsel_addr i (le_refl _)
    have haddri_ne_c1 : addr i ≠ anc base := fun h => (L.hanc_addr base i hc1_used hi) h.symm
    have haddri_ne_c0 : addr i ≠ anc (base + 1) := fun h => (L.hanc_addr (base+1) i hc0_used hi) h.symm
    have hi1 : i - 1 < nAddr := by omega
    refine ⟨⟨hsel, haddr_i, hAnc_c1, hsel_ne_addri, hsel_ne_c1, haddri_ne_c1⟩,
            ⟨hsel, hAnc_c0, hsel_ne_c0⟩,
            ⟨hAnc_c1, hAnc_c0, hAnc_c1_ne_c0⟩, ?_, ?_⟩
    · -- child c1: sel := anc base, block [base+2, base+2+ancCount e)
      refine ih (i - 1) (base + 2) (anc base) (v + 2 ^ i) (by omega) hi1 (by omega)
        (by rw [hsz] at hbase; omega) hAnc_c1
        (fun j hj h => (L.hanc_word base j hc1_used hj) h)
        (fun k hk h => (L.hanc_addr base k hc1_used (by omega)) h)
        (fun s _hs1 hs2 h => ?_)
      · have hs_used : s < ancCount nAddr := by rw [hsz] at hbase; omega
        have : base ≠ s := by omega
        exact this (L.hanc_inj base s hc1_used hs_used h)
    · -- child c0: sel := anc (base+1), block [base+2+ancCount e, base+2+2*ancCount e)
      refine ih (i - 1) (base + 2 + ancCount e) (anc (base + 1)) v (by omega) hi1 (by omega)
        (by rw [hsz] at hbase; omega) hAnc_c0
        (fun j hj h => (L.hanc_word (base+1) j hc0_used hj) h)
        (fun k hk h => (L.hanc_addr (base+1) k hc0_used (by omega)) h)
        (fun s hs1 hs2 h => ?_)
      · have hs_used : s < ancCount nAddr := by rw [hsz] at hbase; omega
        have : base + 1 ≠ s := by omega
        exact this (L.hanc_inj (base+1) s hc0_used hs_used h)

/-! ## PRIMARY DELIVERABLE #2: well-typedness of the read -/

/-- **Well-typedness of the Babbush QROM read** — the obligation the
    `uc_eval_toUCom_acts_on_basis` bridge needs.  Follows from `Layout`. -/
theorem babbushQROMRead_wellTyped (nAddr nWord dim : Nat) (addr word anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) (hn : 0 < nAddr)
    (L : Layout nAddr nWord dim addr word anc root) :
    Gate.WellTyped dim (babbushQROMRead nAddr nWord addr word anc root T) := by
  show Gate.WellTyped dim (qromTree addr word anc nWord T nAddr (nAddr - 1) 0 root 0)
  refine wellTyped_qromTree nAddr nWord dim addr word anc root T L
    nAddr (nAddr - 1) 0 root 0 (le_refl _) (by omega) (by omega)
    (by omega) L.hroot
    (fun j hj h => (L.hword_root j hj) h.symm)
    (fun k hk h => (L.hroot_addr k (by omega)) h)
    (fun s _hs1 hs2 h => (L.hanc_root s (by omega)) h.symm)

#verify_clean nodeCount_eq
#verify_clean ancCount_eq
#verify_clean tcount_qromTree
#verify_clean babbushQROMRead_toffoliCount
#verify_clean wellTyped_qromTree
#verify_clean babbushQROMRead_wellTyped

/-! ## Count smoke tests (independent of `T`, `nWord`, wire placement) -/

example (addr word anc : Nat → Nat) (root : Nat) (T : Nat → Nat) :
    toffoliCount (babbushQROMRead 3 4 addr word anc root T) = 7 := by
  rw [babbushQROMRead_toffoliCount]; norm_num

example (addr word anc : Nat → Nat) (root : Nat) (T : Nat → Nat) :
    toffoliCount (babbushQROMRead 10 8 addr word anc root T) = 1023 := by
  rw [babbushQROMRead_toffoliCount]; norm_num

end FormalRV.Arithmetic.BabbushQROM
