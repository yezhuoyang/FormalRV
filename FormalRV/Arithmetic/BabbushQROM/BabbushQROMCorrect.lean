import FormalRV.Arithmetic.BabbushQROM.BabbushQROMDef
import FormalRV.Arithmetic.Correctness
import FormalRV.Verifier.ProofGate

/-!
# Semantic correctness of the Babbush QROM read

This module proves, in the `Gate.applyNat` Boolean-function semantics, that on a clean input the Babbush
QROM read XORs `T[address]` into the word register. It builds the result bottom-up: the controlled word
copy `leafCopyFrom` (`leafCopyFrom_frame`, `leafCopyFrom_at_word`), the frame of the shared selection tree
(`qromTree_frame`), and the tree's word-wire action `qromTree_word_action`, proved by induction. The
headline `babbushQROMRead_word_action` states that with the root control set and address value
`a < 2^nAddr` on the address wires, each word wire `word J` becomes `f (word J) XOR (T a).testBit J`.
Kernel-checked `decide` smoke tests on a two-bit address and word layout close the file.
-/

namespace FormalRV.Arithmetic.BabbushQROM

open FormalRV.Framework
open FormalRV.Framework.Gate

/-! ## Leaf copy semantics

`leafCopyFrom sel word w k` XORs `f sel` into every word wire `word j`
(`j < k`) whose bit `w.testBit j` is set, leaving all other wires (and `sel`
itself, and word wires with unset/`≥k` bits) untouched.  Requires `sel` to be
disjoint from the targeted word wires and the word wires to be injective. -/

/-- Value at a NON-target wire `p`: unchanged.  `p` is non-target when it differs
    from every `word j` with `j < k` and `w.testBit j`. -/
theorem leafCopyFrom_frame (sel : Nat) (word : Nat → Nat) (w : Nat) (f : Nat → Bool)
    (p : Nat) (k : Nat)
    (hp : ∀ j, j < k → w.testBit j → p ≠ word j) :
    Gate.applyNat (leafCopyFrom sel word w k) f p = f p := by
  induction k with
  | zero => rfl
  | succ m ih =>
    show Gate.applyNat (if w.testBit m then
              seq (leafCopyFrom sel word w m) (Gate.CX sel (word m))
            else leafCopyFrom sel word w m) f p = f p
    by_cases hb : w.testBit m
    · rw [if_pos hb]
      show Gate.applyNat (Gate.CX sel (word m)) (Gate.applyNat (leafCopyFrom sel word w m) f) p = f p
      rw [Gate.applyNat_CX]
      have hpm : p ≠ word m := hp m (Nat.lt_succ_self _) hb
      rw [update_neq _ _ _ _ hpm]
      exact ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))
    · rw [if_neg hb]
      exact ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))

/-- Value at `sel` itself: unchanged, provided `sel` is not a targeted word wire. -/
theorem leafCopyFrom_sel (sel : Nat) (word : Nat → Nat) (w : Nat) (f : Nat → Bool)
    (k : Nat) (hsel : ∀ j, j < k → sel ≠ word j) :
    Gate.applyNat (leafCopyFrom sel word w k) f sel = f sel :=
  leafCopyFrom_frame sel word w f sel k (fun j hj _ => hsel j hj)

/-- Value at a target word wire `word J` (`J < k`, `w.testBit J`): `f (word J)`
    is XOR'd with `f sel`.  Requires `word` injective on `[0,k)` and `sel`
    disjoint from the word wires (so intermediate steps don't disturb `sel`). -/
theorem leafCopyFrom_at_word (sel : Nat) (word : Nat → Nat) (w : Nat) (f : Nat → Bool)
    (k J : Nat) (hJ : J < k) (hbit : w.testBit J)
    (hinj : ∀ a b, a < k → b < k → word a = word b → a = b)
    (hsel : ∀ j, j < k → sel ≠ word j) :
    Gate.applyNat (leafCopyFrom sel word w k) f (word J) = xor (f (word J)) (f sel) := by
  induction k with
  | zero => omega
  | succ m ih =>
    show Gate.applyNat (if w.testBit m then
              seq (leafCopyFrom sel word w m) (Gate.CX sel (word m))
            else leafCopyFrom sel word w m) f (word J) = _
    by_cases hJm : J = m
    · -- J = m: this is the LAST layer, which fires (w.testBit m = hbit under J=m).
      subst hJm
      rw [if_pos hbit]
      show Gate.applyNat (Gate.CX sel (word J)) (Gate.applyNat (leafCopyFrom sel word w J) f) (word J) = _
      rw [Gate.applyNat_CX, update_eq]
      -- inner = f at (word J) and at sel, both untouched by the J-layer copy.
      have hword_J : Gate.applyNat (leafCopyFrom sel word w J) f (word J) = f (word J) :=
        leafCopyFrom_frame sel word w f (word J) J
          (fun j hj _ h => absurd (hinj J j (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hj) h) (by omega))
      have hsel_J : Gate.applyNat (leafCopyFrom sel word w J) f sel = f sel :=
        leafCopyFrom_sel sel word w f J (fun j hj => hsel j (Nat.lt_succ_of_lt hj))
      rw [hword_J, hsel_J]
    · -- J < m: the m-layer (if it fires) targets word m ≠ word J, so frame through it.
      have hJm' : J < m := by omega
      by_cases hb : w.testBit m
      · rw [if_pos hb]
        show Gate.applyNat (Gate.CX sel (word m)) (Gate.applyNat (leafCopyFrom sel word w m) f) (word J) = _
        rw [Gate.applyNat_CX]
        have hne : word J ≠ word m := fun h => hJm (hinj J m (Nat.lt_succ_of_lt hJm') (Nat.lt_succ_self _) h)
        rw [update_neq _ _ _ _ hne]
        exact ih hJm' (fun a b ha hb => hinj a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb))
          (fun j hj => hsel j (Nat.lt_succ_of_lt hj))
      · rw [if_neg hb]
        exact ih hJm' (fun a b ha hb => hinj a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb))
          (fun j hj => hsel j (Nat.lt_succ_of_lt hj))

/-- Value at a word wire `word J` (`J < k`) with an UNSET bit (`¬ w.testBit J`):
    unchanged.  Uses injectivity of `word` on `[0,k)` to rule out collision with
    any targeted (set-bit) wire. -/
theorem leafCopyFrom_at_word_unset (sel : Nat) (word : Nat → Nat) (w : Nat) (f : Nat → Bool)
    (k J : Nat) (hJ : J < k) (hbit : ¬ w.testBit J)
    (hinj : ∀ a b, a < k → b < k → word a = word b → a = b) :
    Gate.applyNat (leafCopyFrom sel word w k) f (word J) = f (word J) :=
  leafCopyFrom_frame sel word w f (word J) k
    (fun j hj hbj h => by
      have hJj : J = j := hinj J j hJ hj h
      exact hbit (hJj ▸ hbj))

/-! ## Selection-tree frame

`qromTree d i base sel v` writes ONLY to word wires and to ancilla slots in its
own block `[base, base + ancCount d)`.  Any wire outside both is preserved. -/

/-- **Tree frame.**  A wire `p` that is not a word wire and not an ancilla slot
    in the subtree's block is left unchanged. -/
theorem qromTree_frame (addr word anc : Nat → Nat) (nWord : Nat) (T : Nat → Nat)
    (f : Nat → Bool) (p : Nat)
    (hword : ∀ j, j < nWord → p ≠ word j) :
    ∀ (d i base sel v : Nat),
      (∀ s, base ≤ s → s < base + ancCount d → p ≠ anc s) →
      Gate.applyNat (qromTree addr word anc nWord T d i base sel v) f p = f p := by
  intro d
  induction d generalizing f with
  | zero =>
    intro i base sel v _hanc
    show Gate.applyNat (leafCopy sel word nWord (T v)) f p = f p
    exact leafCopyFrom_frame sel word (T v) f p nWord (fun j hj _ => hword j hj)
  | succ e ih =>
    intro i base sel v hanc
    have hsz : ancCount (e + 1) = 2 + 2 * ancCount e := rfl
    -- p ≠ anc base, p ≠ anc (base+1) (both in block).
    have hpc1 : p ≠ anc base := hanc base (le_refl _) (by rw [hsz]; omega)
    have hpc0 : p ≠ anc (base + 1) := hanc (base + 1) (by omega) (by rw [hsz]; omega)
    -- Peel the two subtrees (frame each), then the three head gates.
    show Gate.applyNat
          (qromTree addr word anc nWord T e (i - 1) (base + 2 + ancCount e) (anc (base + 1)) v)
          (Gate.applyNat
            (qromTree addr word anc nWord T e (i - 1) (base + 2) (anc base) (v + 2 ^ i))
            (Gate.applyNat (Gate.CX (anc base) (anc (base + 1)))
              (Gate.applyNat (Gate.CX sel (anc (base + 1)))
                (Gate.applyNat (Gate.CCX sel (addr i) (anc base)) f)))) p = f p
    -- c0 subtree block ⊆ [base+2+ancCount e, base+2+2*ancCount e) ⊆ block.
    rw [ih _ (i - 1) (base + 2 + ancCount e) (anc (base + 1)) v
          (fun s hs1 hs2 => hanc s (by omega) (by rw [hsz]; omega))]
    rw [ih _ (i - 1) (base + 2) (anc base) (v + 2 ^ i)
          (fun s hs1 hs2 => hanc s (by omega) (by rw [hsz]; omega))]
    rw [Gate.applyNat_CX, update_neq _ _ _ _ hpc0]
    rw [Gate.applyNat_CX, update_neq _ _ _ _ hpc0]
    rw [Gate.applyNat_CCX, update_neq _ _ _ _ hpc1]

/-! ## Value at `sel` and address wires is preserved by the whole tree

`sel` and every address wire are only ever used as CONTROLS (never targets), so
the tree preserves them.  These follow from `qromTree_frame` once we know
`sel` / `addr t` are outside the word register and the anc block. -/

/-! ## The address-read decomposition helper -/

/-- `a % 2^(i+1) = (if a.testBit i then 2^i else 0) + a % 2^i`: the low `i+1`
    bits split into bit `i` and the low `i` bits. -/
theorem lowBits_succ (a i : Nat) :
    a % 2 ^ (i + 1) = (if a.testBit i then 2 ^ i else 0) + a % 2 ^ i := by
  have h : a % (2 ^ i * 2) = a % 2 ^ i + 2 ^ i * (a / 2 ^ i % 2) := Nat.mod_mul
  rw [← Nat.pow_succ] at h
  have hbit : a.testBit i = (a / 2 ^ i % 2 == 1) := by
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [h, hbit]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with hb | hb <;> simp [hb] <;> ring

/-! ## Head-gate value bookkeeping

The three head gates of an internal node compute the two child select bits from
the parent `sel` and the address bit, on clean child ancillas:
  after `CCX sel (addr i) c1 ; CX sel c0 ; CX c1 c0`,
    `c1 = f sel ∧ f (addr i)` and `c0 = f sel ∧ ¬ f (addr i)`. -/

/-- Value of the two child select wires after the three head gates.  `c1`, `c0`
    are distinct, clean, and distinct from `sel` and `addr i`. -/
theorem head_child_values (sel ai c1 c0 : Nat) (f : Nat → Bool)
    (hc1_clean : f c1 = false) (hc0_clean : f c0 = false)
    (h_sel_c1 : sel ≠ c1) (h_sel_c0 : sel ≠ c0)
    (h_ai_c1 : ai ≠ c1) (h_ai_c0 : ai ≠ c0)
    (h_c1_c0 : c1 ≠ c0) :
    let g := Gate.applyNat (Gate.CX c1 c0)
              (Gate.applyNat (Gate.CX sel c0) (Gate.applyNat (Gate.CCX sel ai c1) f))
    g c1 = (f sel && f ai) ∧ g c0 = (f sel && !f ai)
      ∧ g sel = f sel ∧ g ai = f ai := by
  intro g
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Gate.applyNat (Gate.CX c1 c0)
          (Gate.applyNat (Gate.CX sel c0) (Gate.applyNat (Gate.CCX sel ai c1) f)) c1 = _
    simp only [Gate.applyNat_CX, Gate.applyNat_CCX, update_eq,
      update_neq _ _ _ _ (Ne.symm h_c1_c0), update_neq _ _ _ _ h_c1_c0,
      hc1_clean, Bool.false_xor]
  · show Gate.applyNat (Gate.CX c1 c0)
          (Gate.applyNat (Gate.CX sel c0) (Gate.applyNat (Gate.CCX sel ai c1) f)) c0 = _
    simp only [Gate.applyNat_CX, Gate.applyNat_CCX, update_eq,
      update_neq _ _ _ _ (Ne.symm h_c1_c0), update_neq _ _ _ _ h_c1_c0,
      hc1_clean, hc0_clean, update_neq _ _ _ _ h_sel_c1, Bool.false_xor]
    cases f sel <;> cases f ai <;> rfl
  · show Gate.applyNat (Gate.CX c1 c0)
          (Gate.applyNat (Gate.CX sel c0) (Gate.applyNat (Gate.CCX sel ai c1) f)) sel = _
    simp only [Gate.applyNat_CX, Gate.applyNat_CCX,
      update_neq _ _ _ _ h_sel_c0, update_neq _ _ _ _ h_sel_c1]
  · show Gate.applyNat (Gate.CX c1 c0)
          (Gate.applyNat (Gate.CX sel c0) (Gate.applyNat (Gate.CCX sel ai c1) f)) ai = _
    simp only [Gate.applyNat_CX, Gate.applyNat_CCX,
      update_neq _ _ _ _ h_ai_c0, update_neq _ _ _ _ h_ai_c1]

/-! ## MAIN: shared-selection-tree word action

For a subtree `qromTree d i base sel v` on a clean input where address value `a`
is present on the low `d` address wires (`f (addr t) = a.testBit t` for `t < d`)
and bit `i` is the top examined bit (`i = d - 1` for internal nodes), the word
wire `word J` (`J < nWord`) is XOR'd with
`(f sel) ∧ (T (v + a % 2^d)).testBit J`.  All other bookkeeping (word wires,
address wires, ancillas) — see the frame lemmas.

The disjointness / cleanliness hypotheses are threaded explicitly; they are all
consequences of the `Layout` used for well-typedness plus a clean initial
ancilla region. -/
theorem qromTree_word_action (addr word anc : Nat → Nat) (nWord : Nat) (T : Nat → Nat)
    (a : Nat)
    (winj : ∀ x y, x < nWord → y < nWord → word x = word y → x = y) :
    ∀ (d i base sel v J : Nat) (f : Nat → Bool),
      J < nWord →
      (0 < d → i = d - 1) →
      (∀ t, t < d → f (addr t) = a.testBit t) →
      (∀ s, base ≤ s → s < base + ancCount d → f (anc s) = false) →
      -- sel disjoint from ALL word wires (leaf copies):
      (∀ j, j < nWord → sel ≠ word j) →
      -- anc block disjoint from ALL word wires (each subtree's sel is an anc slot):
      (∀ s j, base ≤ s → s < base + ancCount d → j < nWord → anc s ≠ word j) →
      -- address bits disjoint from ALL word wires:
      (∀ t j, t < d → j < nWord → addr t ≠ word j) →
      -- word J disjoint from the controls / block:
      (word J ≠ sel) →
      (∀ t, t < d → word J ≠ addr t) →
      (∀ s, base ≤ s → s < base + ancCount d → word J ≠ anc s) →
      -- sel disjoint from block + address bits (controls):
      (∀ s, base ≤ s → s < base + ancCount d → sel ≠ anc s) →
      (∀ t, t < d → sel ≠ addr t) →
      -- address bits disjoint from the block:
      (∀ t s, t < d → base ≤ s → s < base + ancCount d → addr t ≠ anc s) →
      -- anc injective on the block:
      (∀ s s', base ≤ s → s < base + ancCount d → base ≤ s' → s' < base + ancCount d →
          anc s = anc s' → s = s') →
      Gate.applyNat (qromTree addr word anc nWord T d i base sel v) f (word J)
        = xor (f (word J)) (f sel && (T (v + a % 2 ^ d)).testBit J) := by
  intro d
  induction d with
  | zero =>
    intro i base sel v J f hJ _hi _haddr _hclean hselword _hancword _haddrword _hwsel _hwaddr _hwanc
      _hsanc _hsaddr _hasanc _hinj
    -- d = 0: leaf.  a % 2^0 = 0, reads T v.
    show Gate.applyNat (leafCopyFrom sel word (T v) nWord) f (word J)
          = xor (f (word J)) (f sel && (T (v + a % 2 ^ 0)).testBit J)
    have ha0 : a % 2 ^ 0 = 0 := by simp [Nat.mod_one]
    rw [ha0, Nat.add_zero]
    by_cases hbit : (T v).testBit J
    · rw [leafCopyFrom_at_word sel word (T v) f nWord J hJ hbit winj hselword]
      rw [Bool.and_comm]; simp [hbit]
    · rw [leafCopyFrom_at_word_unset sel word (T v) f nWord J hJ hbit winj]
      simp [hbit]
  | succ e ih =>
    intro i base sel v J f hJ hi haddr hclean hselword hancword haddrword hwsel hwaddr hwanc hsanc
      hsaddr hasanc hinj
    have hie : i = e := by have := hi (Nat.succ_pos e); omega
    subst hie
    have hsz : ancCount (i + 1) = 2 + 2 * ancCount i := rfl
    -- child slots
    set c1 := anc base with hc1def
    set c0 := anc (base + 1) with hc0def
    -- Range facts for the two child blocks.
    have hb1lo : base ≤ base := le_refl _
    have hb1hi : base < base + ancCount (i + 1) := by rw [hsz]; omega
    have hb0lo : base ≤ base + 1 := by omega
    have hb0hi : base + 1 < base + ancCount (i + 1) := by rw [hsz]; omega
    -- Clean facts for the two child slots.
    have hcl_c1 : f c1 = false := hclean base hb1lo hb1hi
    have hcl_c0 : f c0 = false := hclean (base + 1) hb0lo hb0hi
    -- Distinctness for head_child_values.
    have hci : c1 ≠ c0 := by
      rw [hc1def, hc0def]; exact fun h => by have := hinj base (base+1) hb1lo hb1hi hb0lo hb0hi h; omega
    have h_sel_c1 : sel ≠ c1 := hsanc base hb1lo hb1hi
    have h_sel_c0 : sel ≠ c0 := hsanc (base + 1) hb0lo hb0hi
    have h_ae_c1 : addr i ≠ c1 := hasanc i base (Nat.lt_succ_self _) hb1lo hb1hi
    have h_ae_c0 : addr i ≠ c0 := hasanc i (base + 1) (Nat.lt_succ_self _) hb0lo hb0hi
    -- Head-gate child values.
    obtain ⟨hh_c1, hh_c0, hh_sel, hh_ae⟩ :=
      head_child_values sel (addr i) c1 c0 f hcl_c1 hcl_c0 h_sel_c1 h_sel_c0 h_ae_c1 h_ae_c0 hci
    -- Name the head-state.
    set h0 := Gate.applyNat (Gate.CX c1 c0)
                (Gate.applyNat (Gate.CX sel c0) (Gate.applyNat (Gate.CCX sel (addr i) c1) f))
      with hh0def
    -- Unfold the goal to the two-subtree composition.
    show Gate.applyNat
          (qromTree addr word anc nWord T i (i - 1) (base + 2 + ancCount i) c0 v)
          (Gate.applyNat (qromTree addr word anc nWord T i (i - 1) (base + 2) c1 (v + 2 ^ i)) h0)
          (word J)
        = xor (f (word J)) (f sel && (T (v + a % 2 ^ (i + 1))).testBit J)
    -- Frame: heads don't touch word J.
    have hword_ne_c1 : word J ≠ c1 := hwanc base hb1lo hb1hi
    have hword_ne_c0 : word J ≠ c0 := hwanc (base + 1) hb0lo hb0hi
    have hh0_word : h0 (word J) = f (word J) := by
      rw [hh0def]
      simp only [Gate.applyNat_CX, Gate.applyNat_CCX,
        update_neq _ _ _ _ hword_ne_c0, update_neq _ _ _ _ hword_ne_c1]
    -- Address bit i present in f.
    have hae : f (addr i) = a.testBit i := haddr i (Nat.lt_succ_self _)
    -- === c1 subtree via IH ===
    have hIH1 := ih (i - 1) (base + 2) c1 (v + 2 ^ i) J h0 hJ
      (fun hpos => by omega)
      -- address bits: h0 (addr t) = a.testBit t for t < i.  Heads only touch c1,c0.
      (fun t ht => by
        have hne_c1 : addr t ≠ c1 := hasanc t base (by omega) hb1lo hb1hi
        have hne_c0 : addr t ≠ c0 := hasanc t (base + 1) (by omega) hb0lo hb0hi
        rw [hh0def]
        simp only [Gate.applyNat_CX, Gate.applyNat_CCX,
          update_neq _ _ _ _ hne_c0, update_neq _ _ _ _ hne_c1]
        exact haddr t (by omega))
      -- clean c1 subtree block: h0 (anc s) = false for s ∈ [base+2, base+2+ancCount i).
      (fun s hs1 hs2 => by
        have hs_ne_base : s ≠ base := by omega
        have hs_ne_base1 : s ≠ base + 1 := by omega
        have hanc_ne_c1 : anc s ≠ c1 := by
          rw [hc1def]; exact fun h => hs_ne_base (hinj s base (by omega) (by rw [hsz]; omega) hb1lo hb1hi h)
        have hanc_ne_c0 : anc s ≠ c0 := by
          rw [hc0def]; exact fun h => hs_ne_base1 (hinj s (base+1) (by omega) (by rw [hsz]; omega) hb0lo hb0hi h)
        rw [hh0def]
        simp only [Gate.applyNat_CX, Gate.applyNat_CCX,
          update_neq _ _ _ _ hanc_ne_c0, update_neq _ _ _ _ hanc_ne_c1]
        exact hclean s (by omega) (by rw [hsz]; omega))
      -- c1 = anc base disjoint from all word wires (the new "sel"):
      (fun j hj => hancword base j hb1lo hb1hi hj)
      -- anc block (child) disjoint from all word wires:
      (fun s j hs1 hs2 hj => hancword s j (by omega) (by rw [hsz]; omega) hj)
      -- address bits disjoint from all word wires:
      (fun t j ht hj => haddrword t j (by omega) hj)
      hword_ne_c1
      (fun t ht => hwaddr t (by omega))
      (fun s hs1 hs2 => hwanc s (by omega) (by rw [hsz]; omega))
      -- c1 disjoint from child block slots:
      (fun s hs1 hs2 => by
        rw [hc1def]; exact fun h => by
          have := hinj base s hb1lo hb1hi (by omega) (by rw [hsz]; omega) h; omega)
      -- c1 disjoint from address bits t < i:
      (fun t ht => (hasanc t base (by omega) hb1lo hb1hi).symm)
      (fun t s ht hs1 hs2 => hasanc t s (by omega) (by omega) (by rw [hsz]; omega))
      (fun s s' hs1 hs2 hs1' hs2' => by
        have := hinj s s' (by omega) (by rw [hsz]; omega) (by omega) (by rw [hsz]; omega); omega)
    -- Name the c1-subtree output.
    set g1 := Gate.applyNat (qromTree addr word anc nWord T i (i - 1) (base + 2) c1 (v + 2 ^ i)) h0
      with hg1def
    -- === c0 subtree via IH, input g1 ===
    -- First, the facts about g1 that the c0 IH needs (address bits, clean c0-block,
    -- disjointness) are established by framing the c1 subtree (its block is
    -- [base+2, base+2+ancCount i), disjoint from everything the c0-subtree reads).
    -- Frame helper: c1 subtree preserves any wire outside word ∪ [base+2, base+2+ancCount i).
    have frame1 : ∀ p, (∀ j, j < nWord → p ≠ word j) →
        (∀ s, base + 2 ≤ s → s < base + 2 + ancCount i → p ≠ anc s) →
        g1 p = h0 p := by
      intro p hpw hps
      rw [hg1def]
      exact qromTree_frame addr word anc nWord T h0 p hpw i (i - 1) (base + 2) c1 (v + 2 ^ i) hps
    -- g1 at c0 = h0 c0 (c0 ∉ word, c0 ∉ c1-block).
    have hg1_c0 : g1 c0 = (f sel && !f (addr i)) := by
      rw [frame1 c0 (fun j hj => hancword (base+1) j hb0lo hb0hi hj)
            (fun s hs1 hs2 => by
              rw [hc0def]; exact fun h => by
                have := hinj (base+1) s hb0lo hb0hi (by omega) (by rw [hsz]; omega) h; omega)]
      exact hh_c0
    -- g1 at word J via IH on the c1 subtree.
    have hg1_word : g1 (word J)
        = xor (h0 (word J)) ((h0 c1) && (T ((v + 2 ^ i) + a % 2 ^ i)).testBit J) := hIH1
    -- Now the c0 IH.
    have hIH0 := ih (i - 1) (base + 2 + ancCount i) c0 v J g1 hJ
      (fun hpos => by omega)
      -- address bits in g1: framed from h0, which frames from f.
      (fun t ht => by
        have h_c1_ne : addr t ≠ anc (base) := hasanc t base (by omega) hb1lo hb1hi
        have h_addr_h0 : h0 (addr t) = a.testBit t := by
          rw [hh0def]
          have hne_c1 : addr t ≠ c1 := hasanc t base (by omega) hb1lo hb1hi
          have hne_c0 : addr t ≠ c0 := hasanc t (base + 1) (by omega) hb0lo hb0hi
          simp only [Gate.applyNat_CX, Gate.applyNat_CCX,
            update_neq _ _ _ _ hne_c0, update_neq _ _ _ _ hne_c1]
          exact haddr t (by omega)
        rw [frame1 (addr t)
              (fun j hj => haddrword t j (by omega) hj)
              (fun s hs1 hs2 => hasanc t s (by omega) (by omega) (by rw [hsz]; omega)), h_addr_h0])
      -- clean c0-subtree block in g1: framed from h0 clean.
      (fun s hs1 hs2 => by
        have hs_ne_base : s ≠ base := by omega
        have hs_ne_base1 : s ≠ base + 1 := by omega
        have h0_clean : h0 (anc s) = false := by
          rw [hh0def]
          have hanc_ne_c1 : anc s ≠ c1 := by
            rw [hc1def]; exact fun h => hs_ne_base (hinj s base (by omega) (by rw [hsz]; omega) hb1lo hb1hi h)
          have hanc_ne_c0 : anc s ≠ c0 := by
            rw [hc0def]; exact fun h => hs_ne_base1 (hinj s (base+1) (by omega) (by rw [hsz]; omega) hb0lo hb0hi h)
          simp only [Gate.applyNat_CX, Gate.applyNat_CCX,
            update_neq _ _ _ _ hanc_ne_c0, update_neq _ _ _ _ hanc_ne_c1]
          exact hclean s (by omega) (by rw [hsz]; omega)
        rw [frame1 (anc s)
              (fun j hj => hancword s j (by omega) (by rw [hsz]; omega) hj)
              (fun s' hs1' hs2' => by
                exact fun h => by have := hinj s s' (by omega) (by rw [hsz]; omega) (by omega) (by rw [hsz]; omega) h; omega),
            h0_clean])
      -- c0 disjoint from all word wires:
      (fun j hj => hancword (base+1) j hb0lo hb0hi hj)
      -- c0-subtree block disjoint from all word wires:
      (fun s j hs1 hs2 hj => hancword s j (by omega) (by rw [hsz]; omega) hj)
      -- address bits disjoint from all word wires:
      (fun t j ht hj => haddrword t j (by omega) hj)
      hword_ne_c0
      (fun t ht => hwaddr t (by omega))
      (fun s hs1 hs2 => hwanc s (by omega) (by rw [hsz]; omega))
      -- c0 disjoint from its subtree block:
      (fun s hs1 hs2 => by
        rw [hc0def]; exact fun h => by
          have := hinj (base+1) s hb0lo hb0hi (by omega) (by rw [hsz]; omega) h; omega)
      -- c0 disjoint from address bits:
      (fun t ht => (hasanc t (base+1) (by omega) hb0lo hb0hi).symm)
      (fun t s ht hs1 hs2 => hasanc t s (by omega) (by omega) (by rw [hsz]; omega))
      (fun s s' hs1 hs2 hs1' hs2' => by
        have := hinj s s' (by omega) (by rw [hsz]; omega) (by omega) (by rw [hsz]; omega); omega)
    -- Combine: final goal.
    rw [hIH0, hg1_word, hg1_c0, hh0_word, hh_c1, hae]
    -- Now purely boolean/arith: use lowBits_succ.
    have hlow : a % 2 ^ (i + 1) = (if a.testBit i then 2 ^ i else 0) + a % 2 ^ i := lowBits_succ a i
    -- goal: xor (xor (f (word J)) ((f sel && a.testBit i) && (T (v+2^i + a%2^i)).testBit J))
    --            ((f sel && !a.testBit i) && (T (v + a%2^i)).testBit J)
    --      = xor (f (word J)) (f sel && (T (v + a%2^(i+1))).testBit J)
    rw [hlow]
    cases hb : a.testBit i <;> cases hs : f sel <;>
      simp [hb, hs, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-! ## HEADLINE: the Babbush QROM read XORs `T[address]` into the word register

Instantiating `qromTree_word_action` at the read's entry point (`d = nAddr`,
`base = 0`, `sel = root`, `v = 0`).  With the root control held `true` and the
address value `a < 2^nAddr` on the address wires, each word wire `word J`
receives `f (word J) XOR (T a).testBit J`. -/
theorem babbushQROMRead_word_action (nAddr nWord : Nat) (addr word anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) (a : Nat) (hn : 0 < nAddr) (ha : a < 2 ^ nAddr)
    (winj : ∀ x y, x < nWord → y < nWord → word x = word y → x = y)
    (f : Nat → Bool)
    (haddr : ∀ t, t < nAddr → f (addr t) = a.testBit t)
    (hclean : ∀ s, s < ancCount nAddr → f (anc s) = false)
    (hroot_true : f root = true)
    -- disjointness (all consequences of the well-typedness `Layout`):
    (hselword : ∀ j, j < nWord → root ≠ word j)
    (hancword : ∀ s j, s < ancCount nAddr → j < nWord → anc s ≠ word j)
    (haddrword : ∀ t j, t < nAddr → j < nWord → addr t ≠ word j)
    (hrootanc : ∀ s, s < ancCount nAddr → root ≠ anc s)
    (hrootaddr : ∀ t, t < nAddr → root ≠ addr t)
    (haddranc : ∀ t s, t < nAddr → s < ancCount nAddr → addr t ≠ anc s)
    (hancinj : ∀ s s', s < ancCount nAddr → s' < ancCount nAddr → anc s = anc s' → s = s')
    (J : Nat) (hJ : J < nWord) :
    Gate.applyNat (babbushQROMRead nAddr nWord addr word anc root T) f (word J)
      = xor (f (word J)) ((T a).testBit J) := by
  show Gate.applyNat (qromTree addr word anc nWord T nAddr (nAddr - 1) 0 root 0) f (word J) = _
  have key := qromTree_word_action addr word anc nWord T a winj
    nAddr (nAddr - 1) 0 root 0 J f hJ
    (fun _ => rfl)
    haddr
    (fun s _ hs2 => hclean s (by omega))
    hselword
    (fun s j _ hs2 hj => hancword s j (by omega) hj)
    haddrword
    (hselword J hJ).symm                -- word J ≠ root
    (fun t ht => (haddrword t J ht hJ).symm)  -- word J ≠ addr t
    (fun s _ hs2 => (hancword s J (by omega) hJ).symm)
    (fun s _ hs2 => hrootanc s (by omega))
    (fun t ht => hrootaddr t (by omega))
    (fun t s ht _ hs2 => haddranc t s (by omega) (by omega))
    (fun s s' _ hs2 _ hs2' h => hancinj s s' (by omega) (by omega) h)
  -- a % 2^nAddr = a (since a < 2^nAddr); v = 0; f root = true.
  rw [Nat.zero_add, Nat.mod_eq_of_lt ha, hroot_true, Bool.true_and] at key
  exact key

#verify_clean leafCopyFrom_frame
#verify_clean leafCopyFrom_at_word
#verify_clean head_child_values
#verify_clean qromTree_frame
#verify_clean lowBits_succ
#verify_clean qromTree_word_action
#verify_clean babbushQROMRead_word_action

/-! ## Kernel-checked smoke tests

`nAddr = 2`, `nWord = 2`; layout `addr t = t`, `word j = 10 + j`, `anc s = 20+s`,
`root = 30`, table `T v = v + 1`.  These validate the headline statement against
concrete `decide`-evaluated executions (protect against statement-level bugs). -/
section SmokeTests

private def smA : Nat → Nat := fun t => t
private def smW : Nat → Nat := fun j => 10 + j
private def smAn : Nat → Nat := fun s => 20 + s
private def smT : Nat → Nat := fun v => v + 1

/-- Address 2 = `10₂` (wire 1 set): reads `T 2 = 3 = 11₂` → both word bits set. -/
private def smf2 : Nat → Bool := fun p => p == 1 || p == 30
example : Gate.applyNat (babbushQROMRead 2 2 smA smW smAn 30 smT) smf2 10 = true := by decide
example : Gate.applyNat (babbushQROMRead 2 2 smA smW smAn 30 smT) smf2 11 = true := by decide
example : Gate.applyNat (babbushQROMRead 2 2 smA smW smAn 30 smT) smf2 0 = false := by decide  -- addr 0 preserved
example : Gate.applyNat (babbushQROMRead 2 2 smA smW smAn 30 smT) smf2 1 = true := by decide   -- addr 1 preserved
example : Gate.applyNat (babbushQROMRead 2 2 smA smW smAn 30 smT) smf2 30 = true := by decide   -- root preserved

/-- Address 0: reads `T 0 = 1 = 01₂` → word bit 0 set, bit 1 clear. -/
private def smf0 : Nat → Bool := fun p => p == 30
example : Gate.applyNat (babbushQROMRead 2 2 smA smW smAn 30 smT) smf0 10 = true := by decide
example : Gate.applyNat (babbushQROMRead 2 2 smA smW smAn 30 smT) smf0 11 = false := by decide

end SmokeTests

end FormalRV.Arithmetic.BabbushQROM
