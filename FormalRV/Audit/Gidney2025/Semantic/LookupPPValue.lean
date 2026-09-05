/-
  FormalRV.Audit.Gidney2025.Semantic.LookupPPValue —
  ★★★★★★★★ **STEP 8 OF `lookupPP`: WHAT THE THREE STAGES LEAVE ON EACH BAND.**

  `LookupPPRow.lean` proves `MxLC_lookupPP`: the gadget is a measured block owning exactly
  `2^a - a - 1` record bits, and its qubit register lands on `lookupPPAct`.  That is the LEDGER.
  The `ensures` asks for something the ledger does not say — the VALUE on each of the three bands:

      |addr⟩_q[addrBase, addrBase+a)            the address is returned untouched
      |bitXor(W, y, lookupVal(...))⟩_q[...]     the output band gains the XOR of the selected rows
      |0⟩_q[ppBase, ppBase+2^a)                 EVERY power-product ancilla is back to |0⟩

  ⚠⚠ **THE THIRD IS THE ONE THAT WAS NOT PROVED.**  `MxLC_ppRelease` gives the mixture's SHAPE;
  it never says the qubit register is cleared.  Doing so needs the release's own arithmetic:

    * the measured phase's trip `i` clears exactly the cells STRICTLY BETWEEN `2^(a-1-i)` and
      `2^(a-i)` (§2), so together the trips clear every cell that is not `0` and not a power of two
      (§3 — the `Nat` fact is `Nat.log 2`);
    * the trailing `CX(addrBase+i, ppBase+2^i)` clears cell `2^i`, because that cell holds
      `ppUpto addr (2^i) a`, which IS `bit(addr, i)` (§4); and
    * the trailing `X(ppBase)` clears cell `0`, because the empty product is `1` (`ppUpto_zero`).

  §1 generic `actFold` read-back, §2-§3 the measured phase, §4 `ppUpto` at `0` and at `2^i`,
  §5 the undo loop, §6 the three bands of the whole gadget.
-/
import FormalRV.Audit.Gidney2025.Semantic.LookupPPRow
import FormalRV.QParamSpec.Basis.StridedBand

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.LookupPP

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.Framework (update)
open FormalRV.Audit.Gidney2025.PPRelease (actFold relInnerAct relUndoAct relUndoAll)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto ppUpto_zero)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail (writerCells strideWires valN_var valN_lit valN_add
  valN_mul valN_pow valN_toN writer_proj_support)
open FormalRV.Examples.MeasAdder (specTriple_of_basis_mixture bandMix_support
  bandMix_conjT)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.AnfFold (anfFuel anfFoldN)
open FormalRV.Examples.MeasAdder.Spec (bandMix)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.GateLang (GExpr ArrEnv VarEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)

/-! ## §1.  READING BACK AN `actFold` OF CONSTANT WRITES. -/

theorem update_read_eq (g : BasisFn) (s : Nat) (b : Bool) : update g s b s = b := by
  show (if s = s then b else g s) = b
  rw [if_pos rfl]

/-- ★ a wire the fold never names is untouched. -/
theorem actFold_clear_miss (base : Nat) (wr : Nat → Nat) :
    ∀ (m : Nat) (g : BasisFn) (q : Nat), (∀ s, s < m → base + wr s ≠ q) →
      actFold (fun s f => update f (base + wr s) false) m g q = g q := by
  intro m
  induction m with
  | zero => intro g q _; rfl
  | succ m ih =>
      intro g q h
      show update (actFold (fun s f => update f (base + wr s) false) m g) (base + wr m) false q
        = g q
      rw [update_read_ne _ _ _ _ (Ne.symm (h m (by omega)))]
      exact ih g q (fun s hs => h s (by omega))

/-- ★ …and a wire it does name is `false`. -/
theorem actFold_clear_hit (base : Nat) (wr : Nat → Nat) :
    ∀ (m : Nat) (g : BasisFn) (q : Nat), (∃ s, s < m ∧ base + wr s = q) →
      actFold (fun s f => update f (base + wr s) false) m g q = false := by
  intro m
  induction m with
  | zero => intro _ _ h; obtain ⟨s, hs, _⟩ := h; omega
  | succ m ih =>
      intro g q h
      obtain ⟨s, hs, hq⟩ := h
      show update (actFold (fun s f => update f (base + wr s) false) m g) (base + wr m) false q
        = false
      by_cases hm : base + wr m = q
      · rw [← hm, update_read_eq]
      · rw [update_read_ne _ _ _ _ (Ne.symm hm)]
        by_cases hsm : s = m
        · exact absurd (hsm ▸ hq) hm
        · exact ih g q ⟨s, by omega, hq⟩

/-! ## §2.  ONE TRIP OF THE MEASURED PHASE. -/

/-- ⚠ `ppBase + (1+s) + 2^d` is `(ppBase + (1+s)) + 2^d`; the fold rules of §1 want the offset on
the RIGHT of the base.  Same number, different term. -/
theorem relInnerAct_eq (ppBase k i : Nat) :
    relInnerAct ppBase k i
      = actFold (fun s f => update f (ppBase + ((1 + s) + 2 ^ (k - 1 - i))) false)
          (2 ^ (k - 1 - i) - 1) := by
  unfold relInnerAct
  congr 1
  funext s f
  rw [Nat.add_assoc]

/-- ★★ **TRIP `i` CLEARS EXACTLY THE CELLS STRICTLY BETWEEN `2^(k-1-i)` AND `2^(k-i)`.** -/
theorem relInnerAct_hit (ppBase k i w : Nat) (hik : i < k) (g : BasisFn)
    (h1 : 2 ^ (k - 1 - i) < w) (h2 : w < 2 ^ (k - i)) :
    relInnerAct ppBase k i g (ppBase + w) = false := by
  have hd : k - i = (k - 1 - i) + 1 := by omega
  have hpow : (2 : Nat) ^ (k - i) = 2 ^ (k - 1 - i) + 2 ^ (k - 1 - i) := by
    rw [hd, pow_succ]; omega
  rw [relInnerAct_eq]
  refine actFold_clear_hit ppBase _ _ g _ ⟨w - 2 ^ (k - 1 - i) - 1, by omega, by omega⟩

/-- ★ …and touches nothing else. -/
theorem relInnerAct_miss (ppBase k i q : Nat) (g : BasisFn)
    (h : ∀ w, 2 ^ (k - 1 - i) < w → w < 2 ^ (k - i) → ppBase + w ≠ q) (hik : i < k) :
    relInnerAct ppBase k i g q = g q := by
  have hd : k - i = (k - 1 - i) + 1 := by omega
  have hpow : (2 : Nat) ^ (k - i) = 2 ^ (k - 1 - i) + 2 ^ (k - 1 - i) := by
    rw [hd, pow_succ]; omega
  rw [relInnerAct_eq]
  refine actFold_clear_miss ppBase _ _ g q (fun s hs => ?_)
  exact h ((1 + s) + 2 ^ (k - 1 - i)) (by omega) (by omega)

/-! ## §3.  THE WHOLE MEASURED PHASE. -/

theorem relFold_hit (ppBase k : Nat) : ∀ (m w : Nat), m ≤ k → ∀ g : BasisFn,
    (∃ i, i < m ∧ 2 ^ (k - 1 - i) < w ∧ w < 2 ^ (k - i)) →
      actFold (relInnerAct ppBase k) m g (ppBase + w) = false := by
  intro m
  induction m with
  | zero => intro _ _ _ h; obtain ⟨i, hi, _⟩ := h; omega
  | succ m ih =>
      intro w hm g h
      obtain ⟨i, hi, h1, h2⟩ := h
      show relInnerAct ppBase k m (actFold (relInnerAct ppBase k) m g) (ppBase + w) = false
      by_cases him : i = m
      · subst him
        exact relInnerAct_hit ppBase k i w (by omega) _ h1 h2
      · rw [relInnerAct_miss ppBase k m (ppBase + w) _ ?_ (by omega)]
        · exact ih w (by omega) g ⟨i, by omega, h1, h2⟩
        · intro v hv1 hv2 hveq
          -- ★ trip `i` (`i < m`) clears a STRICTLY HIGHER interval than trip `m`, so `w` — which
          --   `h1`/`h2` put in trip `i`'s — cannot also be in trip `m`'s.
          have hvw : v = w := by omega
          subst hvw
          have hle : (2 : Nat) ^ (k - m) ≤ 2 ^ (k - 1 - i) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega

theorem relFold_miss (ppBase k : Nat) : ∀ (m : Nat) (q : Nat), m ≤ k → ∀ g : BasisFn,
    (∀ i w, i < m → 2 ^ (k - 1 - i) < w → w < 2 ^ (k - i) → ppBase + w ≠ q) →
      actFold (relInnerAct ppBase k) m g q = g q := by
  intro m
  induction m with
  | zero => intro _ _ _ _; rfl
  | succ m ih =>
      intro q hm g h
      show relInnerAct ppBase k m (actFold (relInnerAct ppBase k) m g) q = g q
      rw [relInnerAct_miss ppBase k m q _ (fun w h1 h2 => h m w (by omega) h1 h2) (by omega)]
      exact ih q (by omega) g (fun i w hi h1 h2 => h i w (by omega) h1 h2)

/-- ★★★ **THE `Nat` FACT: BELOW `2^k`, EVERY CELL THAT IS NEITHER `0` NOR A POWER OF TWO LIES
STRICTLY BETWEEN TWO CONSECUTIVE POWERS**, and the trip that clears it is `i = k-1-j`. -/
theorem between_powers (k w : Nat) (hw : 0 < w) (hlt : w < 2 ^ k)
    (hnp : ∀ j, j < k → w ≠ 2 ^ j) :
    ∃ i, i < k ∧ 2 ^ (k - 1 - i) < w ∧ w < 2 ^ (k - i) := by
  have hw0 : w ≠ 0 := by omega
  have hj : Nat.log 2 w < k := Nat.log_lt_of_lt_pow hw0 hlt
  have hle : 2 ^ Nat.log 2 w ≤ w := Nat.pow_log_le_self 2 hw0
  have hup : w < 2 ^ (Nat.log 2 w + 1) := Nat.lt_pow_succ_log_self (by omega) w
  refine ⟨k - 1 - Nat.log 2 w, by omega, ?_, ?_⟩
  · have he : k - 1 - (k - 1 - Nat.log 2 w) = Nat.log 2 w := by omega
    rw [he]
    have := hnp (Nat.log 2 w) hj
    omega
  · have he : k - (k - 1 - Nat.log 2 w) = Nat.log 2 w + 1 := by omega
    rw [he]
    exact hup

/-- ★★★★ **AFTER THE MEASURED PHASE, EVERY NON-POWER CELL BELOW `2^k` IS `|0⟩`.** -/
theorem relPhase_clears (ppBase k w : Nat) (g : BasisFn) (hw : 0 < w) (hlt : w < 2 ^ k)
    (hnp : ∀ j, j < k → w ≠ 2 ^ j) :
    actFold (relInnerAct ppBase k) k g (ppBase + w) = false :=
  relFold_hit ppBase k k w (le_refl k) g (between_powers k w hw hlt hnp)

/-- ★★ …and the cells it must NOT clear — `0` and the powers — survive. -/
theorem relPhase_keeps (ppBase k w : Nat) (g : BasisFn)
    (hnp : w = 0 ∨ ∃ j, j < k ∧ w = 2 ^ j) :
    actFold (relInnerAct ppBase k) k g (ppBase + w) = g (ppBase + w) := by
  refine relFold_miss ppBase k k (ppBase + w) (le_refl k) g (fun i v hi h1 h2 hveq => ?_)
  have hvw : v = w := by omega
  subst hvw
  rcases hnp with rfl | ⟨j, hj, rfl⟩
  · have : (1 : Nat) ≤ 2 ^ (k - 1 - i) := Nat.one_le_two_pow
    omega
  · -- `2^j` is not strictly between `2^(k-1-i)` and `2^(k-i) = 2^(k-1-i)+2^(k-1-i)`
    have hd : k - i = (k - 1 - i) + 1 := by omega
    have hpow : (2 : Nat) ^ (k - i) = 2 ^ (k - 1 - i) + 2 ^ (k - 1 - i) := by
      rw [hd, pow_succ]; omega
    have hcmp : 2 ^ j ≤ 2 ^ (k - 1 - i) ∨ 2 ^ (k - 1 - i) + 2 ^ (k - 1 - i) ≤ 2 ^ j := by
      rcases Nat.lt_or_ge j (k - 1 - i + 1) with hlt2 | hge2
      · exact Or.inl (Nat.pow_le_pow_right (by omega) (by omega))
      · refine Or.inr ?_
        have : (2 : Nat) ^ (k - 1 - i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hge2
        rw [pow_succ] at this
        omega
    omega

/-! ## §4.  `ppUpto` AT THE CELLS THE UNDO LOOP TOUCHES. -/

theorem testBit_two_pow_self_or_not (i m : Nat) :
    Nat.testBit (2 ^ i) m = decide (i = m) := by
  rw [Nat.testBit_two_pow]

theorem ppUpto_two_pow_below (addr i : Nat) : ∀ m, m ≤ i → ppUpto addr (2 ^ i) m = true := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro hm
      show (ppUpto addr (2 ^ i) m && (!Nat.testBit (2 ^ i) m || Nat.testBit addr m)) = true
      rw [ih (by omega), testBit_two_pow_self_or_not, decide_eq_false (show i ≠ m by omega)]
      rfl

/-- ★★★ **CELL `2^i` OF THE PRODUCT TREE HOLDS `bit(addr, i)`.**  The mask `2^i` selects index `i`
and nothing else, so "every index the mask selects is set in `addr`" IS `bit(addr, i)`. -/
theorem ppUpto_two_pow (addr i : Nat) : ∀ m, i < m → ppUpto addr (2 ^ i) m
    = Nat.testBit addr i := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
      intro hm
      show (ppUpto addr (2 ^ i) m && (!Nat.testBit (2 ^ i) m || Nat.testBit addr m)) = _
      rcases Nat.lt_or_ge i m with hlt | hge
      · rw [ih hlt, testBit_two_pow_self_or_not, decide_eq_false (show i ≠ m by omega)]
        simp
      · have him : i = m := by omega
        subst him
        rw [ppUpto_two_pow_below addr i i (le_refl i), testBit_two_pow_self_or_not,
          decide_eq_true rfl]
        simp


/-! ## §5.  THE UNDO LOOP.

`for 0 ≤ i < k: CX(addrBase+i, ppBase+2^i)` writes cell `2^i` and READS `addrBase+i`.  The reads
are never clobbered — the whole address register sits strictly below `ppBase` — and the writes are
at distinct cells, so trip `i` sees the state the loop STARTED in. -/

theorem relUndoFold_miss (addrBase ppBase : Nat) : ∀ (m : Nat) (g : BasisFn) (q : Nat),
    (∀ j, j < m → ppBase + 2 ^ j ≠ q) →
      actFold (relUndoAct addrBase ppBase) m g q = g q := by
  intro m
  induction m with
  | zero => intro _ _ _; rfl
  | succ m ih =>
      intro g q h
      show update (actFold (relUndoAct addrBase ppBase) m g) (ppBase + 2 ^ m)
          (xor (actFold (relUndoAct addrBase ppBase) m g (ppBase + 2 ^ m))
            (actFold (relUndoAct addrBase ppBase) m g (addrBase + m))) q = g q
      rw [update_read_ne _ _ _ _ (Ne.symm (h m (by omega)))]
      exact ih g q (fun j hj => h j (by omega))

/-- ★★ **TRIP `i` XORS CELL `2^i` WITH ADDRESS BIT `i`, BOTH READ FROM THE INITIAL STATE.** -/
theorem relUndoFold_hit (addrBase ppBase : Nat) : ∀ (m i : Nat), i < m → addrBase + m ≤ ppBase →
    ∀ g : BasisFn,
      actFold (relUndoAct addrBase ppBase) m g (ppBase + 2 ^ i)
        = xor (g (ppBase + 2 ^ i)) (g (addrBase + i)) := by
  intro m
  induction m with
  | zero => intro i hi _ _; omega
  | succ m ih =>
      intro i hi hsep g
      by_cases him : i = m
      · subst him
        have hA : actFold (relUndoAct addrBase ppBase) i g (ppBase + 2 ^ i)
            = g (ppBase + 2 ^ i) := by
          refine relUndoFold_miss addrBase ppBase i g _ (fun j hj => ?_)
          have : (2 : Nat) ^ j < 2 ^ i := Nat.pow_lt_pow_right (by omega) hj
          omega
        have hB : actFold (relUndoAct addrBase ppBase) i g (addrBase + i)
            = g (addrBase + i) := by
          refine relUndoFold_miss addrBase ppBase i g _ (fun j hj => ?_)
          have : (1 : Nat) ≤ 2 ^ j := Nat.one_le_two_pow
          omega
        show update (actFold (relUndoAct addrBase ppBase) i g) (ppBase + 2 ^ i)
            (xor (actFold (relUndoAct addrBase ppBase) i g (ppBase + 2 ^ i))
              (actFold (relUndoAct addrBase ppBase) i g (addrBase + i))) (ppBase + 2 ^ i) = _
        rw [update_read_eq, hA, hB]
      · have hne : ppBase + 2 ^ i ≠ ppBase + 2 ^ m := by
          have : (2 : Nat) ^ i < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        show update (actFold (relUndoAct addrBase ppBase) m g) (ppBase + 2 ^ m)
            (xor (actFold (relUndoAct addrBase ppBase) m g (ppBase + 2 ^ m))
              (actFold (relUndoAct addrBase ppBase) m g (addrBase + m))) (ppBase + 2 ^ i) = _
        rw [update_read_ne _ _ _ _ hne]
        exact ih i (by omega) (by omega) g

/-! ## §6.  ★★★★★ WHAT EACH STAGE LEAVES ALONE.

One predicate covers all three stages: `powerProduct` and the release touch nothing BELOW `ppBase`,
the table loop touches nothing AT OR ABOVE `addrBase`.  Both facts are pure wire arithmetic and both
come from the block's own `requires`. -/

/-- `F` leaves every wire satisfying `P` alone. -/
def FixesOn (P : Nat → Prop) (F : BasisFn → BasisFn) : Prop :=
  ∀ (g : BasisFn) (q : Nat), P q → F g q = g q

theorem FixesOn_write (P : Nat → Prop) (w : Nat) (val : BasisFn → Bool) (hw : ¬ P w) :
    FixesOn P (fun g => update g w (val g)) := by
  intro g q hq
  exact update_read_ne _ _ _ _ (fun h => hw (h ▸ hq))

theorem FixesOn_comp {P : Nat → Prop} {F G : BasisFn → BasisFn}
    (hF : FixesOn P F) (hG : FixesOn P G) : FixesOn P (fun g => G (F g)) := by
  intro g q hq
  show G (F g) q = g q
  rw [hG (F g) q hq, hF g q hq]

theorem FixesOn_actFold (P : Nat → Prop) (act : Nat → BasisFn → BasisFn) :
    ∀ m, (∀ i, i < m → FixesOn P (act i)) → FixesOn P (actFold act m) := by
  intro m
  induction m with
  | zero => intro _ g q _; rfl
  | succ m ih =>
      intro h g q hq
      show act m (actFold act m g) q = g q
      rw [h m (by omega) _ q hq, ih (fun i hi => h i (by omega)) g q hq]

theorem FixesOn_foldl (P : Nat → Prop) (act : Nat → BasisFn → BasisFn) (m : Nat)
    (h : ∀ i, i < m → FixesOn P (act i)) :
    FixesOn P (fun g => (List.range m).foldl (fun h i => act i h) g) := by
  intro g q hq
  show (List.range m).foldl (fun h i => act i h) g q = g q
  rw [← FormalRV.Audit.Gidney2025.TableLoop.actFold_eq_foldl act m g]
  exact FixesOn_actFold P act m h g q hq

/-! ### §6a.  `powerProduct` and the release touch nothing below `ppBase`. -/

theorem FixesOn_ppPrefixAct (addrBase ppBase : Nat) :
    FixesOn (fun q => q < ppBase)
      (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct addrBase ppBase) := by
  unfold FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct
  exact FixesOn_comp (F := fun g => update g ppBase (!g ppBase))
    (G := fun h => update h (ppBase + 1) (xor (h (ppBase + 1)) (h addrBase)))
    (FixesOn_write _ ppBase (fun g => !g ppBase) (by omega))
    (FixesOn_write _ (ppBase + 1) _ (by omega))

theorem FixesOn_ppOuterAct (addrBase ppBase t : Nat) :
    FixesOn (fun q => q < ppBase)
      (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOuterAct addrBase ppBase t) := by
  have hone : (1 : Nat) ≤ 2 ^ (1 + t) := Nat.one_le_two_pow
  unfold FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOuterAct
  refine FixesOn_comp (F := fun g => update g (ppBase + 2 ^ (1 + t))
      (xor (g (ppBase + 2 ^ (1 + t))) (g (addrBase + (1 + t)))))
    (G := fun h => (List.range (2 ^ (1 + t) - 1)).foldl
      (fun g s => FormalRV.Audit.GidneyEkera2021.SemanticProof.ppInnerAct addrBase ppBase
        (1 + t) s g) h)
    (FixesOn_write _ _ _ (by omega)) ?_
  refine FixesOn_foldl _ _ _ (fun s hs => ?_)
  unfold FormalRV.Audit.GidneyEkera2021.SemanticProof.ppInnerAct
  exact FixesOn_write _ _ _ (by omega)

theorem FixesOn_ppAct (a addrBase ppBase : Nat) :
    FixesOn (fun q => q < ppBase) (ppAct a addrBase ppBase) := by
  unfold ppAct
  refine FixesOn_comp (F := FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct addrBase ppBase)
    (G := fun g => FormalRV.Audit.GidneyEkera2021.SemanticProof.ppFold addrBase ppBase (a - 1) g)
    (FixesOn_ppPrefixAct addrBase ppBase) ?_
  unfold FormalRV.Audit.GidneyEkera2021.SemanticProof.ppFold
  exact FixesOn_foldl _ _ _ (fun t _ => FixesOn_ppOuterAct addrBase ppBase t)

theorem FixesOn_relInnerAct (ppBase k i : Nat) :
    FixesOn (fun q => q < ppBase) (relInnerAct ppBase k i) := by
  rw [relInnerAct_eq]
  exact FixesOn_actFold _ _ _ (fun s _ => FixesOn_write _ _ (fun _ => false) (by omega))

theorem FixesOn_relAct (a addrBase ppBase : Nat) :
    FixesOn (fun q => q < ppBase) (relAct a addrBase ppBase) := by
  unfold relAct
  refine FixesOn_comp (F := actFold (relInnerAct ppBase a) a)
    (G := relUndoAll a addrBase ppBase)
    (FixesOn_actFold _ _ _ (fun i _ => FixesOn_relInnerAct ppBase a i)) ?_
  unfold relUndoAll
  refine FixesOn_comp (F := actFold (relUndoAct addrBase ppBase) a)
    (G := fun h => update h ppBase (!h ppBase))
    (FixesOn_actFold _ _ _ (fun i _ => ?_)) (FixesOn_write _ ppBase _ (by omega))
  unfold relUndoAct
  exact FixesOn_write _ _ _ (by have : (1 : Nat) ≤ 2 ^ i := Nat.one_le_two_pow; omega)

/-! ### §6b.  the table loop touches nothing at or above `addrBase`. -/

theorem FixesOn_tblInner (addrBase : Nat) (tanf : Nat → Nat)
    (tOff ppBase posBase posStride S j : Nat) (hlt : posBase + posStride * j < addrBase) :
    FixesOn (fun q => addrBase ≤ q)
      (FormalRV.Audit.Gidney2025.TableLoop.tblInner tanf tOff ppBase posBase posStride S j) := by
  by_cases hb : FormalRV.Audit.Gidney2025.TableLoop.tblBit tanf tOff S j
  · have hunf : FormalRV.Audit.Gidney2025.TableLoop.tblInner tanf tOff ppBase posBase posStride S j
        = fun g => update g (posBase + posStride * j)
            (xor (g (posBase + posStride * j)) (g (ppBase + S))) := by
      funext g
      show (if FormalRV.Audit.Gidney2025.TableLoop.tblBit tanf tOff S j then _ else g) = _
      rw [if_pos hb]
    rw [hunf]
    exact FixesOn_write _ _ _ (by omega)
  · intro g q _
    show (if FormalRV.Audit.Gidney2025.TableLoop.tblBit tanf tOff S j then _ else g) q = g q
    rw [if_neg hb]

theorem FixesOn_tblAll (addrBase : Nat) (tanf : Nat → Nat)
    (tOff ppBase posBase posStride W A : Nat) (hstride : 0 < posStride)
    (hsep : posBase + posStride * W ≤ addrBase) :
    FixesOn (fun q => addrBase ≤ q)
      (FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W A) := by
  refine FixesOn_foldl _ _ _ (fun S _ => FixesOn_foldl _ _ _ (fun j hj => ?_))
  have hmul : posStride * j < posStride * W := Nat.mul_lt_mul_of_pos_left hj hstride
  exact FixesOn_tblInner addrBase tanf tOff ppBase posBase posStride S j (by omega)


/-! ## §7.  ★★★★★★★★ THE THREE BANDS OF `lookupPPAct`. -/

/-- ★★ `powerProduct`'s act on the two bands the row reads — `ppPrefix_bands` then `ppFold_bands`,
both from GE2021's lane, at `m := a - 1`. -/
theorem ppAct_bands (a addrBase ppBase addr : Nat) (ha : 0 < a) (hsep : addrBase + a ≤ ppBase)
    (g : BasisFn)
    (hz : ∀ S, S < 2 ^ a → g (ppBase + S) = false)
    (haddr : ∀ j, j < a → g (addrBase + j) = Nat.testBit addr j) :
    (∀ S, S < 2 ^ a → ppAct a addrBase ppBase g (ppBase + S) = ppUpto addr S a)
    ∧ (∀ j, j < a → ppAct a addrBase ppBase g (addrBase + j) = Nat.testBit addr j) := by
  obtain ⟨plow, phigh, paddr⟩ :=
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefix_bands addrBase ppBase a addr ha hsep g
      hz haddr
  obtain ⟨flow, _, faddr⟩ :=
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppFold_bands addrBase ppBase a addr hsep
      (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct addrBase ppBase g)
      plow phigh paddr (a - 1) (by omega)
  have he : a - 1 + 1 = a := by omega
  rw [he] at flow
  exact ⟨flow, faddr⟩

/-- ★★★★★★ **THE RELEASE RETURNS EVERY POWER-PRODUCT CELL TO `|0⟩`.**

Three cases, and each is a different mechanism.  Cell `0` holds the EMPTY product, which is `1`, and
the trailing `X` clears it.  Cell `2^i` holds `ppUpto addr (2^i) a = bit(addr,i)`, and the trailing
`CX(addrBase+i, ppBase+2^i)` XORs it with the same bit.  Every other cell lies strictly between two
consecutive powers and was cleared by the MEASURED phase (§3). -/
theorem relAct_clears_pp (a addrBase ppBase addr w : Nat) (ha : 0 < a)
    (hsep : addrBase + a ≤ ppBase) (p : BasisFn) (hw : w < 2 ^ a)
    (hpp : ∀ S, S < 2 ^ a → p (ppBase + S) = ppUpto addr S a)
    (haddr : ∀ j, j < a → p (addrBase + j) = Nat.testBit addr j) :
    relAct a addrBase ppBase p (ppBase + w) = false := by
  have hqaddr : ∀ j, j < a →
      actFold (relInnerAct ppBase a) a p (addrBase + j) = p (addrBase + j) := fun j hj =>
    FixesOn_actFold _ _ a (fun i _ => FixesOn_relInnerAct ppBase a i) p (addrBase + j) (by omega)
  by_cases hw0 : w = 0
  · subst hw0
    have hkeep : actFold (relInnerAct ppBase a) a p (ppBase + 0) = p (ppBase + 0) :=
      relPhase_keeps ppBase a 0 p (Or.inl rfl)
    have hU : actFold (relUndoAct addrBase ppBase) a
        (actFold (relInnerAct ppBase a) a p) ppBase
        = actFold (relInnerAct ppBase a) a p ppBase := by
      refine relUndoFold_miss addrBase ppBase a _ ppBase (fun j hj => ?_)
      have : (1 : Nat) ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    have htrue : actFold (relInnerAct ppBase a) a p ppBase = true := by
      have h0 : actFold (relInnerAct ppBase a) a p (ppBase + 0) = p (ppBase + 0) := hkeep
      rw [Nat.add_zero] at h0
      rw [h0, show p ppBase = p (ppBase + 0) from by rw [Nat.add_zero],
        hpp 0 (Nat.one_le_two_pow), ppUpto_zero]
    show update (actFold (relUndoAct addrBase ppBase) a (actFold (relInnerAct ppBase a) a p))
        ppBase (!(actFold (relUndoAct addrBase ppBase) a
          (actFold (relInnerAct ppBase a) a p) ppBase)) (ppBase + 0) = false
    rw [Nat.add_zero, update_read_eq, hU, htrue]
    rfl
  by_cases hpow : ∃ i, i < a ∧ w = 2 ^ i
  · obtain ⟨i, hi, rfl⟩ := hpow
    have h2i : (1 : Nat) ≤ 2 ^ i := Nat.one_le_two_pow
    have h2ia : (2 : Nat) ^ i < 2 ^ a := Nat.pow_lt_pow_right (by omega) hi
    have hkeep : actFold (relInnerAct ppBase a) a p (ppBase + 2 ^ i) = p (ppBase + 2 ^ i) :=
      relPhase_keeps ppBase a (2 ^ i) p (Or.inr ⟨i, hi, rfl⟩)
    have hU := relUndoFold_hit addrBase ppBase a i hi (by omega)
      (actFold (relInnerAct ppBase a) a p)
    show update (actFold (relUndoAct addrBase ppBase) a (actFold (relInnerAct ppBase a) a p))
        ppBase (!(actFold (relUndoAct addrBase ppBase) a
          (actFold (relInnerAct ppBase a) a p) ppBase)) (ppBase + 2 ^ i) = false
    rw [update_read_ne _ _ _ _ (by omega), hU, hkeep, hqaddr i hi, hpp (2 ^ i) h2ia,
      haddr i hi, ppUpto_two_pow addr i a hi]
    exact Bool.xor_self _
  · have hclear : actFold (relInnerAct ppBase a) a p (ppBase + w) = false :=
      relPhase_clears ppBase a w p (by omega) hw (fun j hj hEq => hpow ⟨j, hj, hEq⟩)
    have hU : actFold (relUndoAct addrBase ppBase) a
        (actFold (relInnerAct ppBase a) a p) (ppBase + w)
        = actFold (relInnerAct ppBase a) a p (ppBase + w) := by
      refine relUndoFold_miss addrBase ppBase a _ _ (fun j hj hEq => ?_)
      exact hpow ⟨j, hj, by omega⟩
    show update (actFold (relUndoAct addrBase ppBase) a (actFold (relInnerAct ppBase a) a p))
        ppBase (!(actFold (relUndoAct addrBase ppBase) a
          (actFold (relInnerAct ppBase a) a p) ppBase)) (ppBase + w) = false
    rw [update_read_ne _ _ _ _ (by omega), hU, hclear]

/-- ★ the accumulator only reads the power-product cells the loop actually visits. -/
theorem tblAcc_congr (tanf : Nat → Nat) (tOff j : Nat) (sel sel' : Nat → Bool) : ∀ A : Nat,
    (∀ S, S < A → sel S = sel' S) →
      FormalRV.Audit.Gidney2025.TableLoop.tblAcc tanf tOff sel j A
        = FormalRV.Audit.Gidney2025.TableLoop.tblAcc tanf tOff sel' j A := by
  intro A
  induction A with
  | zero => intro _; rfl
  | succ A ih =>
      intro h
      show xor (FormalRV.Audit.Gidney2025.TableLoop.tblAcc tanf tOff sel j A)
          (FormalRV.Audit.Gidney2025.TableLoop.tblBit tanf tOff A j && sel A) = _
      rw [ih (fun S hS => h S (by omega)), h A (by omega)]
      rfl

/-- ★★★★★★★★ **THE THREE BANDS OF THE WHOLE GADGET.**

Address unchanged; power products back to `|0⟩`; output band XORed with the ANF fold — which is
`lookupVal`'s model.  Every hypothesis is a conjunct of `lookupPP`'s own `requires` plus the
`assumes`' own two bands. -/
theorem lookupPPAct_bands (a W addrBase ppBase posBase posStride tOff addr : Nat)
    (tanf : Nat → Nat) (g : BasisFn)
    (ha : 0 < a) (hstride : 0 < posStride)
    (hsep1 : posBase + posStride * W ≤ addrBase) (hsep2 : addrBase + a ≤ ppBase)
    (hz : ∀ S, S < 2 ^ a → g (ppBase + S) = false)
    (haddr : ∀ j, j < a → g (addrBase + j) = Nat.testBit addr j) :
    (∀ j, j < a →
        lookupPPAct a W addrBase ppBase posBase posStride tOff tanf g (addrBase + j)
          = Nat.testBit addr j)
    ∧ (∀ S, S < 2 ^ a →
        lookupPPAct a W addrBase ppBase posBase posStride tOff tanf g (ppBase + S) = false)
    ∧ (∀ j, j < W →
        lookupPPAct a W addrBase ppBase posBase posStride tOff tanf g (posBase + posStride * j)
          = xor (g (posBase + posStride * j))
              (Nat.testBit
                (FormalRV.Audit.Gidney2025.AnfFold.anfFoldN tanf a W tOff addr (2 ^ a)) j)) := by
  have hsep : posBase + posStride * W ≤ ppBase := by omega
  obtain ⟨hppS, hppA⟩ := ppAct_bands a addrBase ppBase addr ha hsep2 g hz haddr
  -- the table loop leaves everything at or above `addrBase` alone
  have htblFix := FixesOn_tblAll addrBase tanf tOff ppBase posBase posStride W (2 ^ a) hstride
    hsep1 (ppAct a addrBase ppBase g)
  -- …so the state the release sees still carries the product tree and the address
  have htS : ∀ S, S < 2 ^ a →
      FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W (2 ^ a)
        (ppAct a addrBase ppBase g) (ppBase + S) = ppUpto addr S a := by
    intro S hS
    rw [htblFix (ppBase + S) (by omega)]
    exact hppS S hS
  have htA : ∀ j, j < a →
      FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W (2 ^ a)
        (ppAct a addrBase ppBase g) (addrBase + j) = Nat.testBit addr j := by
    intro j hj
    rw [htblFix (addrBase + j) (by omega)]
    exact hppA j hj
  obtain ⟨_, hout⟩ := FormalRV.Audit.Gidney2025.TableLoop.tbl_outer_fold tanf tOff ppBase posBase
    posStride W hstride hsep (ppAct a addrBase ppBase g) (2 ^ a)
  refine ⟨fun j hj => ?_, fun S hS => ?_, fun j hj => ?_⟩
  · -- ADDRESS: the release fixes everything below `ppBase`
    rw [show lookupPPAct a W addrBase ppBase posBase posStride tOff tanf g (addrBase + j)
        = relAct a addrBase ppBase
            (FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W
              (2 ^ a) (ppAct a addrBase ppBase g)) (addrBase + j) from rfl,
      FixesOn_relAct a addrBase ppBase _ (addrBase + j) (by omega)]
    exact htA j hj
  · -- POWER PRODUCTS: back to |0>
    exact relAct_clears_pp a addrBase ppBase addr S ha hsep2 _ hS htS htA
  · -- OUTPUT: the XOR of the selected table rows
    have hmul : posStride * j < posStride * W := Nat.mul_lt_mul_of_pos_left hj hstride
    rw [show lookupPPAct a W addrBase ppBase posBase posStride tOff tanf g
          (posBase + posStride * j)
        = relAct a addrBase ppBase
            (FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W
              (2 ^ a) (ppAct a addrBase ppBase g)) (posBase + posStride * j) from rfl,
      FixesOn_relAct a addrBase ppBase _ (posBase + posStride * j) (by omega),
      hout j hj, FixesOn_ppAct a addrBase ppBase g (posBase + posStride * j) (by omega)]
    congr 1
    rw [tblAcc_congr tanf tOff j _ (fun S => ppUpto addr S a) (2 ^ a) (fun S hS => hppS S hS)]
    refine FormalRV.Audit.Gidney2025.TableLoop.tblAcc_eq_anfFold_bit tanf a W tOff addr
      (fun S => ppUpto addr S a) (fun S => ?_) j hj (2 ^ a)
    rw [FormalRV.Audit.Gidney2025.SubmaskPP.subProd_eq_ppProd addr S a,
      FormalRV.Audit.GidneyEkera2021.SemanticProof.ppProd_eq addr S a]


/-! ## §8.  THE SPEC BLOCK, READ FROM THE FILE. -/

qparmspec_def gLookupPPReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "lookupPP"



/-! ### §8a.  ONE CELL OF A CONTIGUOUS BAND WHOSE BASE IS NOT `0`.

`BasisRail.writerCells_range_mem` is stated at `Band.range Space.q (lit 0) E` — `lookupPP`'s two
contiguous bands both start at a VARIABLE (`addrBase`, `ppBase`), so it does not apply.  These are
its two general-base analogues, proved exactly as `BasisStridedBand.writerCells_strided_mem` is. -/

theorem writerCells_rangeAt_mem (de : DefEnv) (F : Nat) (c : Ctx) (LO HI e : SExpr)
    (lo hi v : Nat)
    (hlo : SExpr.evalF de F c LO = (lo : ℂ)) (hhi : SExpr.evalF de F c HI = (hi : ℂ))
    (he : SExpr.evalF de F c e = (v : ℂ)) :
    ∀ p ∈ writerCells de F c (Writer.ketE e (Band.range Space.q LO HI)),
      ∃ j, j < hi - lo ∧ p.1 = lo + j ∧ p.2 = Nat.testBit v j := by
  intro p hp
  simp only [writerCells,
    FormalRV.QParamSpec.BasisRail.wires_range_q de F c LO HI lo hi hlo hhi,
    FormalRV.QParamSpec.BasisRail.strideWires,
    FormalRV.QParamSpec.BasisRail.valN_toN he, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hq
  simp only [List.length_map, List.length_range, Nat.zero_add] at hlt
  refine ⟨q.2, hlt, ?_, by simp⟩
  simp only [List.getElem_map, List.getElem_range] at hget
  simp [hget]

theorem writerCells_rangeConst_mem (de : DefEnv) (F : Nat) (c : Ctx) (LO HI : SExpr)
    (lo hi : Nat) (bit : Bool)
    (hlo : SExpr.evalF de F c LO = (lo : ℂ)) (hhi : SExpr.evalF de F c HI = (hi : ℂ)) :
    ∀ p ∈ writerCells de F c (Writer.ketConst bit (Band.range Space.q LO HI)),
      ∃ j, j < hi - lo ∧ p.1 = lo + j ∧ p.2 = bit := by
  intro p hp
  simp only [writerCells,
    FormalRV.QParamSpec.BasisRail.wires_range_q de F c LO HI lo hi hlo hhi,
    FormalRV.QParamSpec.BasisRail.strideWires, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hq
  simp only [List.length_map, List.length_range, Nat.zero_add] at hlt
  refine ⟨q.2, hlt, ?_, rfl⟩
  simp only [List.getElem_map, List.getElem_range] at hget
  simp [hget]



theorem notMem_strideWires (base st n w : Nat) (h : ∀ i, i < n → w ≠ base + st * i) :
    w ∉ strideWires base st n := by
  intro hw
  rw [FormalRV.QParamSpec.BasisRail.strideWires, List.mem_map] at hw
  obtain ⟨i, hi, he⟩ := hw
  exact h i (List.mem_range.mp hi) he.symm

theorem mem_strideWires (base st n i : Nat) (hi : i < n) :
    base + st * i ∈ strideWires base st n := by
  rw [FormalRV.QParamSpec.BasisRail.strideWires, List.mem_map]
  exact ⟨i, List.mem_range.mpr hi, rfl⟩

/-! ## §9.  ★★★★★★★★ THE ROW.

`specTriple_of_basis_mixture` is the driver a MEASURING row needs: what a mixture owes is a
SUPPORT fact, not an equality, and §5 of `LookupPPRow` produces exactly that.  Everything else is
§7's three bands, read through the `ensures`' three writer cells. -/

/-- the `assumes`' writer, transcribed from the parse — checked by `lp_assumes`. -/
def lpAddrW : Writer :=
  Writer.ketE (SExpr.var "addr")
    (Band.range Space.q (SExpr.var "addrBase") ((SExpr.var "addrBase").add (SExpr.var "a")))

def lpPosBand : Band :=
  Band.strided Space.q (SExpr.var "posBase")
    ((SExpr.var "posBase").add ((SExpr.var "posStride").mul (SExpr.var "W")))
    (SExpr.var "posStride")

def lpPPW : Writer :=
  Writer.ketConst false
    (Band.range Space.q (SExpr.var "ppBase")
      ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a"))))

def lpPre : Writer :=
  (lpAddrW.tensor (Writer.ketE (SExpr.var "y") lpPosBand)).tensor lpPPW

/-- the `ensures`' value expression: `bitXor(W, y, lookupVal(a, W, tOff, addr))`. -/
def lpOutE : SExpr :=
  SExpr.app "bitXor"
    [SExpr.var "W", SExpr.var "y",
      SExpr.app "lookupVal"
        [SExpr.var "a", SExpr.var "W", SExpr.var "tOff", SExpr.var "addr"]]

def lpPost : Writer :=
  (lpAddrW.tensor (Writer.ketE lpOutE lpPosBand)).tensor lpPPW

/-- ★★★★★ **THE TRANSCRIPTION IS THE FILE.** -/
theorem lp_binders : gLookupPPReq.binders
    = [("addr", some ((SExpr.lit 2).pow (SExpr.var "a"))),
       ("y", some ((SExpr.lit 2).pow (SExpr.var "W")))] := rfl

theorem lp_assumes : gLookupPPReq.assumes = some { ket := Ket.w lpPre } := rfl
theorem lp_ensures : gLookupPPReq.ensures = some { ket := Ket.w lpPost } := rfl

/-- ★★★★★★★★★ **`lookupPP` SATISFIES ITS `specTriple`.**

Every hypothesis is either a `requires` conjunct of the block, a context binding for one of its
eight parameters, or the array environment holding the ANF table.  The conclusion is the parsed
obligation itself, over the command the parsed body LOWERS to (`LookupPPRow.lookupPP_lower`). -/
theorem lookupPP_correct (F : Nat) (c : Ctx)
    (dim a W addrBase ppBase posBase posStride tOff cb : Nat) (tanf : Nat → Nat)
    (hAc : c.lookupVar "a" = ((a : Nat) : ℂ))
    (hWc : c.lookupVar "W" = ((W : Nat) : ℂ))
    (hABc : c.lookupVar "addrBase" = ((addrBase : Nat) : ℂ))
    (hPBc : c.lookupVar "ppBase" = ((ppBase : Nat) : ℂ))
    (hPOc : c.lookupVar "posBase" = ((posBase : Nat) : ℂ))
    (hPSc : c.lookupVar "posStride" = ((posStride : Nat) : ℂ))
    (hTOc : c.lookupVar "tOff" = ((tOff : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ))
    (ha : 0 < a) (hstride : 0 < posStride)
    (hsep1 : posBase + posStride * W ≤ addrBase) (hsep2 : addrBase + a ≤ ppBase)
    (hdim : ppBase + 2 ^ a ≤ dim) (hcbd : cb + (2 ^ a - a - 1) ≤ dim)
    (hcb : ppBase + 2 ^ a ≤ cb) :
    specTriple gLookupPPReq gDefs (F + anfFuel a W (2 ^ a) + 2 + (W + 1)) c dim
      (lookupPPCom dim a W addrBase ppBase posBase posStride tOff cb tanf) := by
  refine specTriple_of_basis_mixture gLookupPPReq gDefs (F + anfFuel a W (2 ^ a) + 2 + (W + 1))
    c dim _ lpPre lpPost lp_assumes lp_ensures rfl ?_
  rw [lp_binders]
  intro av hav yv hyv
  set Fu : Nat := F + anfFuel a W (2 ^ a) + 2 + (W + 1) with hFu
  set cc : Ctx := (c.withVar "addr" ((av : Nat) : ℂ)).withVar "y" ((yv : Nat) : ℂ) with hcc
  -- ── the eight parameters, and the table, survive the two binders ──────────────
  have lA : cc.lookupVar "a" = ((a : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hAc
  have lW : cc.lookupVar "W" = ((W : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hWc
  have lAB : cc.lookupVar "addrBase" = ((addrBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hABc
  have lPB : cc.lookupVar "ppBase" = ((ppBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hPBc
  have lPO : cc.lookupVar "posBase" = ((posBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hPOc
  have lPS : cc.lookupVar "posStride" = ((posStride : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hPSc
  have lTO : cc.lookupVar "tOff" = ((tOff : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hTOc
  have lAddr : cc.lookupVar "addr" = ((av : Nat) : ℂ) := by
    rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have lY : cc.lookupVar "y" = ((yv : Nat) : ℂ) := by
    rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have lArr : ∀ j, cc.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ) := by
    intro j; rw [hcc]; simpa [Ctx.withVar, Ctx.lookupArr] using harr j
  have vA : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "a") = ((a : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lA
  have vW : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "W") = ((W : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lW
  have vAB : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "addrBase") = ((addrBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lAB
  have vPB : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "ppBase") = ((ppBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lPB
  have vPO : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "posBase") = ((posBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lPO
  have vPS : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "posStride") = ((posStride : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lPS
  have vTO : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "tOff") = ((tOff : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lTO
  have vAddr : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "addr") = ((av : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lAddr
  have vY : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "y") = ((yv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lY
  -- ── the binder bound the `assumes` declares ───────────────────────────────────
  have havlt : av < 2 ^ a := by
    have he : SExpr.evalF gDefs Fu c ((SExpr.lit 2).pow (SExpr.var "a")) = ((2 ^ a : Nat) : ℂ) :=
      valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hAc)
    rwa [valN_toN he] at hav
  -- ── the three bands' wire lists ───────────────────────────────────────────────
  have hwA : Band.wires gDefs Fu cc (Band.range Space.q (SExpr.var "addrBase")
      ((SExpr.var "addrBase").add (SExpr.var "a"))) = strideWires addrBase 1 a := by
    rw [FormalRV.QParamSpec.BasisRail.wires_range_q gDefs Fu cc _ _ addrBase (addrBase + a)
      (vAB _) (valN_add _ _ _ _ _ addrBase a (vAB _) (vA _))]
    congr 1
    omega
  have hwPP : Band.wires gDefs Fu cc (Band.range Space.q (SExpr.var "ppBase")
      ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a"))))
      = strideWires ppBase 1 (2 ^ a) := by
    rw [FormalRV.QParamSpec.BasisRail.wires_range_q gDefs Fu cc _ _ ppBase (ppBase + 2 ^ a)
      (vPB _) (valN_add _ _ _ _ _ ppBase (2 ^ a) (vPB _)
        (valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _) (vA _)))]
    congr 1
    omega
  have hwPos : Band.wires gDefs Fu cc lpPosBand = strideWires posBase posStride W := by
    rw [lpPosBand, FormalRV.QParamSpec.BasisRail.wires_strided_q gDefs Fu cc _ _ _ posBase
      (posBase + posStride * W) posStride (vPO _)
      (valN_add _ _ _ _ _ posBase (posStride * W) (vPO _)
        (valN_mul _ _ _ _ _ posStride W (vPS _) (vW _))) (vPS _) hstride]
    congr 1
    rw [show posBase + posStride * W - posBase = posStride * W from by omega]
    exact FormalRV.QParamSpec.BasisRail.stride_cells W posStride hstride
  -- ── the basis state the `assumes` prepares ────────────────────────────────────
  set g0 : BasisFn := (strideWires ppBase 1 (2 ^ a)).foldl (fun g w => setAt g w false)
      (writeBits (strideWires posBase posStride W) yv
        (writeBits (strideWires addrBase 1 a) av (fun _ => false))) with hg0
  have hbasis : basisOf gDefs Fu cc lpPre (fun _ => false) = g0 := by
    show (Band.wires gDefs Fu cc (Band.range Space.q (SExpr.var "ppBase")
          ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a"))))).foldl
        (fun g w => setAt g w false)
        (writeBits (Band.wires gDefs Fu cc lpPosBand)
          (toN (SExpr.evalF gDefs Fu cc (SExpr.var "y")))
          (writeBits (Band.wires gDefs Fu cc (Band.range Space.q (SExpr.var "addrBase")
              ((SExpr.var "addrBase").add (SExpr.var "a"))))
            (toN (SExpr.evalF gDefs Fu cc (SExpr.var "addr"))) (fun _ => false))) = g0
    rw [hwA, hwPP, hwPos, valN_toN (vAddr _), valN_toN (vY _)]
  -- ── reading the four bands out of that state ──────────────────────────────────
  have hnotPP : ∀ w, w < ppBase → w ∉ strideWires ppBase 1 (2 ^ a) := by
    intro w hw
    exact notMem_strideWires ppBase 1 (2 ^ a) w (fun i _ => by omega)
  have hnotPos : ∀ w, addrBase ≤ w → w ∉ strideWires posBase posStride W := by
    intro w hw
    refine notMem_strideWires posBase posStride W w (fun i hi => ?_)
    have : posStride * i < posStride * W := Nat.mul_lt_mul_of_pos_left hi hstride
    omega
  have hnotAddr : ∀ w, ppBase ≤ w → w ∉ strideWires addrBase 1 a := by
    intro w hw
    exact notMem_strideWires addrBase 1 a w (fun i hi => by omega)
  have hg0addr : ∀ j, j < a → g0 (addrBase + j) = Nat.testBit av j := by
    intro j hj
    rw [hg0, FormalRV.QParamSpec.BasisRail.foldl_setAtBit_notMem false _ _ _
        (hnotPP _ (by omega)),
      FormalRV.QParamSpec.BasisRail.writeBits_stride_off posBase posStride yv W _ _
        (fun i hi => by
          have : posStride * i < posStride * W := Nat.mul_lt_mul_of_pos_left hi hstride
          omega)]
    have h := FormalRV.QParamSpec.BasisRail.writeBits_stride_at addrBase 1 av (by omega) a
      (fun _ => false) j hj
    rwa [Nat.one_mul] at h
  have hg0pos : ∀ j, j < W → g0 (posBase + posStride * j) = Nat.testBit yv j := by
    intro j hj
    have hmul : posStride * j < posStride * W := Nat.mul_lt_mul_of_pos_left hj hstride
    rw [hg0, FormalRV.QParamSpec.BasisRail.foldl_setAtBit_notMem false _ _ _
        (hnotPP _ (by omega))]
    exact FormalRV.QParamSpec.BasisRail.writeBits_stride_at posBase posStride yv hstride W _ j hj
  have hg0pp : ∀ S, S < 2 ^ a → g0 (ppBase + S) = false := by
    intro S hS
    rw [hg0]
    refine FormalRV.QParamSpec.BasisRail.foldl_setAtBit_mem false _ _ _ ?_
    have h := mem_strideWires ppBase 1 (2 ^ a) S hS
    rwa [Nat.one_mul] at h
  have hg0cb : ∀ i, i < 2 ^ a - a - 1 → g0 (cb + i) = false := by
    intro i _
    rw [hg0, FormalRV.QParamSpec.BasisRail.foldl_setAtBit_notMem false _ _ _
        (notMem_strideWires ppBase 1 (2 ^ a) _ (fun t ht => by omega)),
      FormalRV.QParamSpec.BasisRail.writeBits_stride_off posBase posStride yv W _ _
        (fun t ht => by
          have : posStride * t < posStride * W := Nat.mul_lt_mul_of_pos_left ht hstride
          omega),
      FormalRV.QParamSpec.BasisRail.writeBits_stride_off addrBase 1 av a _ _
        (fun t ht => by omega)]
  -- ── the `ensures`' value, at the fuel the row declares ────────────────────────
  have hlv : SExpr.evalF gDefs (F + W + anfFuel a W (2 ^ a) + 2) cc
      (SExpr.app "lookupVal" [SExpr.var "a", SExpr.var "W", SExpr.var "tOff", SExpr.var "addr"])
      = ((anfFoldN tanf a W tOff av (2 ^ a) : Nat) : ℂ) :=
    FormalRV.Audit.Gidney2025.AnfFold.lookupVal_value_at tanf a W tOff av (F + W) cc lArr
      _ _ _ _ vA vW vTO vAddr
  rw [show F + W + anfFuel a W (2 ^ a) + 2 = F + anfFuel a W (2 ^ a) + 2 + W from by omega] at hlv
  have hxor := FormalRV.Audit.Gidney2025.AnfFold.bitXor_value_at yv
      (anfFoldN tanf a W tOff av (2 ^ a)) W (F + anfFuel a W (2 ^ a) + 2) cc
      (SExpr.var "W") (SExpr.var "y")
      (SExpr.app "lookupVal" [SExpr.var "a", SExpr.var "W", SExpr.var "tOff", SExpr.var "addr"])
      (vW _) (vY _) hlv
  rw [← hFu] at hxor
  -- ── the ledger and the three bands ────────────────────────────────────────────
  have hcount : (posBase + posStride * W - posBase + posStride - 1) / posStride = W := by
    rw [show posBase + posStride * W - posBase = posStride * W from by omega]
    exact FormalRV.QParamSpec.BasisRail.stride_cells W posStride hstride
  have hchan := MxLC_lookupPP dim a W addrBase ppBase posBase posStride tOff cb tanf ha hstride
    hsep1 hsep2 hdim hcbd hcb g0 hg0cb
  obtain ⟨hbA, hbPP, hbOut⟩ := lookupPPAct_bands a W addrBase ppBase posBase posStride tOff av
    tanf g0 ha hstride hsep1 hsep2 hg0pp hg0addr
  refine ⟨bandMix dim cb (2 ^ a - a - 1)
      (lookupPPAct a W addrBase ppBase posBase posStride tOff tanf g0),
    bandMix_conjT dim cb (2 ^ a - a - 1) _, ?_, ?_⟩
  · refine bandMix_support dim cb _ (2 ^ a - a - 1) _ ?_
    intro h hh
    refine writer_proj_support gDefs Fu cc dim lpPost rfl h ?_
    intro q hq
    rcases List.mem_append.mp hq with hl | hr
    · rcases List.mem_append.mp hl with h1 | h2
      · -- THE ADDRESS BAND — returned untouched
        obtain ⟨j, hj, hq1, hq2⟩ := writerCells_rangeAt_mem gDefs Fu cc _ _ _ addrBase
          (addrBase + a) av (vAB _) (valN_add _ _ _ _ _ addrBase a (vAB _) (vA _)) (vAddr _) q h1
        refine ⟨by omega, ?_⟩
        rw [hq1, hq2, hh (addrBase + j) (by omega)]
        exact hbA j (by omega)
      · -- THE OUTPUT BAND — XORed with the ANF fold
        obtain ⟨j, hj, hq1, hq2⟩ := FormalRV.QParamSpec.BasisStridedBand.writerCells_strided_mem
          gDefs Fu cc _ _ _ lpOutE posBase (posBase + posStride * W) posStride W
          (FormalRV.QParamSpec.BasisRail.xorNN W yv (anfFoldN tanf a W tOff av (2 ^ a)))
          (vPO _) (valN_add _ _ _ _ _ posBase (posStride * W) (vPO _)
            (valN_mul _ _ _ _ _ posStride W (vPS _) (vW _))) (vPS _) hstride hcount hxor q h2
        have hmul : posStride * j < posStride * W := Nat.mul_lt_mul_of_pos_left hj hstride
        refine ⟨by omega, ?_⟩
        rw [hq1, hq2, hh (posBase + posStride * j) (by omega), hbOut j hj, hg0pos j hj,
          FormalRV.QParamSpec.BasisRail.testBit_xorNN yv
            (anfFoldN tanf a W tOff av (2 ^ a)) W j hj]
    · -- THE POWER-PRODUCT BAND — back to |0>
      obtain ⟨S, hS, hq1, hq2⟩ := writerCells_rangeConst_mem gDefs Fu cc _ _ ppBase (ppBase + 2 ^ a)
        false (vPB _) (valN_add _ _ _ _ _ ppBase (2 ^ a) (vPB _)
          (valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _) (vA _))) q hr
      refine ⟨by omega, ?_⟩
      rw [hq1, hq2, hh (ppBase + S) (by omega)]
      exact hbPP S (by omega)
  · rw [hbasis]
    exact hchan

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lp_binders
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lp_assumes
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lp_ensures
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_correct



/-! ## §10.  ★★★★★★★★★ THE ROW IS ABOUT THE ARTIFACT, AND IT IS NOT VACUOUS. -/

/-- ★★★★★★★★★ **`lookupPP`'s ROW, FROM THE FILE.**

The command is not supplied: it is what `70_Gidney2025.prog`'s `lookupPP` body ELABORATES and
LOWERS to (`LookupPPRow.lookupPP_lower`, itself anchored on three `rfl` parse pins).  The
obligation is the parsed `spec` block.  Nothing between them is hand-written.

⚠ `hTie` is the one genuinely new hypothesis: the spec-side `Ctx` and the circuit-side `ArrEnv`
must hold the SAME ANF table.  Without it the two halves would be about different tables. -/
theorem lookupPP_row_from_the_parse (F gf : Nat) (c : Ctx) (aenv : ArrEnv) (env : VarEnv)
    (dim a W addrBase ppBase posBase posStride tOff cb : Nat)
    (eA : (GExpr.var "a").eval env aenv = a)
    (eW : (GExpr.var "W").eval env aenv = W)
    (eAB : (GExpr.var "addrBase").eval env aenv = addrBase)
    (ePB : (GExpr.var "ppBase").eval env aenv = ppBase)
    (ePO : (GExpr.var "posBase").eval env aenv = posBase)
    (ePS : (GExpr.var "posStride").eval env aenv = posStride)
    (eTO : (GExpr.var "tOff").eval env aenv = tOff)
    (eCB : (GExpr.var "cb").eval env aenv = cb)
    (hAc : c.lookupVar "a" = ((a : Nat) : ℂ))
    (hWc : c.lookupVar "W" = ((W : Nat) : ℂ))
    (hABc : c.lookupVar "addrBase" = ((addrBase : Nat) : ℂ))
    (hPBc : c.lookupVar "ppBase" = ((ppBase : Nat) : ℂ))
    (hPOc : c.lookupVar "posBase" = ((posBase : Nat) : ℂ))
    (hPSc : c.lookupVar "posStride" = ((posStride : Nat) : ℂ))
    (hTOc : c.lookupVar "tOff" = ((tOff : Nat) : ℂ))
    (hTie : ∀ j, c.lookupArr "Tanf" j = ((arrAt aenv "Tanf" j : Nat) : ℂ))
    (ha : 0 < a) (hstride : 0 < posStride)
    (hsep1 : posBase + posStride * W ≤ addrBase) (hsep2 : addrBase + a ≤ ppBase)
    (hdim : ppBase + 2 ^ a ≤ dim) (hcbd : cb + (2 ^ a - a - 1) ≤ dim)
    (hcb : ppBase + 2 ^ a ≤ cb) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets aenv (gf + 12) env lookupPPBody).toBaseCom aenv dim env 0 = some C
        ∧ specTriple gLookupPPReq gDefs (F + anfFuel a W (2 ^ a) + 2 + (W + 1)) c dim C :=
  ⟨lookupPPCom dim a W addrBase ppBase posBase posStride tOff cb (arrAt aenv "Tanf"),
    lookupPP_lower dim a W addrBase ppBase posBase posStride tOff cb gf aenv env
      eA eW eAB ePB ePO ePS eTO eCB,
    lookupPP_correct F c dim a W addrBase ppBase posBase posStride tOff cb
      (arrAt aenv "Tanf") hAc hWc hABc hPBc hPOc hPSc hTOc hTie ha hstride hsep1 hsep2 hdim
      hcbd hcb⟩

/-! ### §10a.  ⚠⚠ ANTI-VACUITY — the `ensures` MOVES the output band.

A row whose `ensures` happened to restate its `assumes` would be satisfied by `Circ.skip`, and no
`#verify_clean` can see that.  So the smallest real instance is exhibited: `a = W = 1`, output wire
`0`, address wire `1`, product tree on wires `2,3`, and the ANF table `Tanf = [0, 1]`.  At address
`1` the gadget FLIPS the output bit — `Com.cskip` does not. -/

/-- the ANF fold at that instance is `1`, not `0`. -/
theorem anfFold_is_one_at_the_witness_table :
    anfFoldN (fun j => if j = 1 then 1 else 0) 1 1 0 1 (2 ^ 1) = 1 := by decide

/-- ★★★ **…and the gadget's act really flips output wire `0`.**  Every hypothesis here is an
instance of `lookupPP`'s own `requires` and `assumes`. -/
theorem lookupPP_flips_the_output_bit (g : BasisFn)
    (hz : ∀ S, S < 2 ^ 1 → g (2 + S) = false)
    (haddr : ∀ j, j < 1 → g (1 + j) = Nat.testBit 1 j) :
    lookupPPAct 1 1 1 2 0 1 0 (fun j => if j = 1 then 1 else 0) g 0 = !(g 0) := by
  have h := (lookupPPAct_bands 1 1 1 2 0 1 0 1 (fun j => if j = 1 then 1 else 0) g
    (by omega) (by omega) (by omega) (by omega) hz haddr).2.2 0 (by omega)
  rw [show (0 : Nat) + 1 * 0 = 0 from by omega] at h
  rw [h, anfFold_is_one_at_the_witness_table]
  cases g 0 <;> rfl

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.update_read_eq
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.actFold_clear_miss
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.actFold_clear_hit
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relInnerAct_hit
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relInnerAct_miss
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relFold_hit
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relFold_miss
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.between_powers
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relPhase_clears
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relPhase_keeps
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.ppUpto_two_pow
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relUndoFold_miss
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relUndoFold_hit
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.FixesOn_ppAct
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.FixesOn_relAct
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.FixesOn_tblAll
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.ppAct_bands
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relAct_clears_pp
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.tblAcc_congr
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPPAct_bands
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.writerCells_rangeAt_mem
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.writerCells_rangeConst_mem
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_row_from_the_parse
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.anfFold_is_one_at_the_witness_table
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_flips_the_output_bit


/-! ## §11.  ★★★★★★★★★ THE ROW'S BOUNDS **ARE** THE PARSED `requires`.

⚠⚠ **§9's `lookupPP_correct` TAKES HAND-WRITTEN ℕ PROPOSITIONS AND NEVER READS
`gLookupPPReq.requires`.**  That is exactly the failure mode
`reading-the-parsed-spec-is-not-using-it` records: eight Lean hypotheses that I *assert* correspond
to the artifact's eight conjuncts.  This section closes that: `lookupPP_bounds_of_requires`
DERIVES every one of them from `SProp'.holds` of the parsed column, so the row's precondition is
the file's precondition and cannot drift from it.

⚠⚠ **AND THE TWO ARE NOT LITERALLY THE SAME PROPOSITION.**  `SProp'.holds` compares at **ℤ** with
EXACT subtraction (`CmpOp.rel` over `toI`), so the artifact's seventh conjunct is
`(cb + 2^a) - a - 1 ≤ dim` over ℤ, while §9 asks for `cb + (2^a - a - 1) ≤ dim` over ℕ-monus.  They
agree only because `a + 1 ≤ 2^a`, which is `Nat.lt_two_pow_self` — NOT something `omega` knows. -/

theorem valN_toI {de : DefEnv} {fuel : Nat} {c : Ctx} {e : SExpr} {n : Nat}
    (h : SExpr.evalF de fuel c e = (n : ℂ)) : toI (SExpr.evalF de fuel c e) = (n : ℤ) := by
  rw [h]; exact FormalRV.QParamSpec.BasisRail.toI_cast n

theorem toI_intCast (m : ℤ) : toI ((m : ℤ) : ℂ) = m := by
  show ⌊(((m : ℤ) : ℂ)).re⌋ = m
  rw [Complex.intCast_re, Int.floor_intCast]

/-- ⚠ the corpus has `valN_add`/`valN_mul`/`valN_pow` but NO `sub` — because a `.sub` need not be
a ℕ.  This is its ℂ-valued analogue, proved exactly as `valN_add` is (`SExpr.evalF` is compiled by
well-founded recursion on the fuel, so it does NOT reduce by `show`; the equation lemma plus the
two sub-values in one `simp only` pass is what works). -/
theorem evalF_sub (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : ℂ)
    (ha : SExpr.evalF de fuel c a = x) (hb : SExpr.evalF de fuel c b = y) :
    SExpr.evalF de fuel c (SExpr.sub a b) = x - y := by
  simp only [SExpr.evalF, ha, hb]

/-- ★★★★★★★★★ **EVERY BOUND `lookupPP_correct` USES IS A CONJUNCT OF THE PARSED `requires`.**

The hypotheses are only the eight parameter bindings and `dim`'s — i.e. what it MEANS for the
context to describe this call.  Nothing about wire layout is assumed: it is all read out of
`gLookupPPReq.requires`, so if the artifact's `requires` is edited this theorem is what breaks. -/
theorem lookupPP_bounds_of_requires (fuel : Nat) (cc : Ctx)
    (dim a W addrBase ppBase posBase posStride cb : Nat)
    (vA : SExpr.evalF gDefs fuel cc (SExpr.var "a") = ((a : Nat) : ℂ))
    (vW : SExpr.evalF gDefs fuel cc (SExpr.var "W") = ((W : Nat) : ℂ))
    (vAB : SExpr.evalF gDefs fuel cc (SExpr.var "addrBase") = ((addrBase : Nat) : ℂ))
    (vPB : SExpr.evalF gDefs fuel cc (SExpr.var "ppBase") = ((ppBase : Nat) : ℂ))
    (vPO : SExpr.evalF gDefs fuel cc (SExpr.var "posBase") = ((posBase : Nat) : ℂ))
    (vPS : SExpr.evalF gDefs fuel cc (SExpr.var "posStride") = ((posStride : Nat) : ℂ))
    (vCB : SExpr.evalF gDefs fuel cc (SExpr.var "cb") = ((cb : Nat) : ℂ))
    (vD : SExpr.evalF gDefs fuel cc (SExpr.var "dim") = ((dim : Nat) : ℂ))
    (hReq : SProp'.holds gDefs fuel cc gLookupPPReq.requires) :
    0 < a ∧ 0 < W ∧ 0 < posStride ∧ posBase + posStride * W ≤ addrBase ∧ addrBase + a ≤ ppBase
      ∧ ppBase + 2 ^ a ≤ dim ∧ cb + (2 ^ a - a - 1) ≤ dim ∧ ppBase + 2 ^ a ≤ cb := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hReq
  have vP2 : SExpr.evalF gDefs fuel cc ((SExpr.lit 2).pow (SExpr.var "a"))
      = ((2 ^ a : Nat) : ℂ) := valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _) vA
  have hone : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have hz := valN_toI (valN_lit gDefs fuel cc 0)
  -- (1) `0 < a`
  have g1 : toI (SExpr.evalF gDefs fuel cc (SExpr.lit 0))
      < toI (SExpr.evalF gDefs fuel cc (SExpr.var "a")) := h1
  rw [hz, valN_toI vA] at g1
  -- (2) `0 < W`
  have g2 : toI (SExpr.evalF gDefs fuel cc (SExpr.lit 0))
      < toI (SExpr.evalF gDefs fuel cc (SExpr.var "W")) := h2
  rw [hz, valN_toI vW] at g2
  -- (3) `0 < posStride`
  have g3 : toI (SExpr.evalF gDefs fuel cc (SExpr.lit 0))
      < toI (SExpr.evalF gDefs fuel cc (SExpr.var "posStride")) := h3
  rw [hz, valN_toI vPS] at g3
  -- (4) `posBase + posStride*W ≤ addrBase`
  have g4 : toI (SExpr.evalF gDefs fuel cc
        ((SExpr.var "posBase").add ((SExpr.var "posStride").mul (SExpr.var "W"))))
      ≤ toI (SExpr.evalF gDefs fuel cc (SExpr.var "addrBase")) := h4
  rw [valN_toI (valN_add _ _ _ _ _ posBase (posStride * W) vPO
      (valN_mul _ _ _ _ _ posStride W vPS vW)), valN_toI vAB] at g4
  -- (5) `addrBase + a ≤ ppBase`
  have g5 : toI (SExpr.evalF gDefs fuel cc ((SExpr.var "addrBase").add (SExpr.var "a")))
      ≤ toI (SExpr.evalF gDefs fuel cc (SExpr.var "ppBase")) := h5
  rw [valN_toI (valN_add _ _ _ _ _ addrBase a vAB vA), valN_toI vPB] at g5
  -- (6) `ppBase + 2^a ≤ dim`
  have g6 : toI (SExpr.evalF gDefs fuel cc
        ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a"))))
      ≤ toI (SExpr.evalF gDefs fuel cc (SExpr.var "dim")) := h6
  rw [valN_toI (valN_add _ _ _ _ _ ppBase (2 ^ a) vPB vP2), valN_toI vD] at g6
  -- (7) ⚠ THE EXACT-SUBTRACTION CONJUNCT: `(cb + 2^a) - a - 1 ≤ dim`, over ℤ
  have hs1 : SExpr.evalF gDefs fuel cc
      (((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "a"))).sub (SExpr.var "a"))
      = ((cb + 2 ^ a : Nat) : ℂ) - ((a : Nat) : ℂ) :=
    evalF_sub gDefs fuel cc _ _ _ _ (valN_add _ _ _ _ _ cb (2 ^ a) vCB vP2) vA
  have hs2 : SExpr.evalF gDefs fuel cc
      ((((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "a"))).sub (SExpr.var "a")).sub
        (SExpr.lit 1))
      = ((((cb + 2 ^ a : Nat) : ℤ) - (a : ℤ) - 1 : ℤ) : ℂ) := by
    rw [evalF_sub gDefs fuel cc _ _ _ _ hs1 (valN_lit gDefs fuel cc 1)]
    push_cast
    ring
  have g7 : toI (SExpr.evalF gDefs fuel cc
        ((((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "a"))).sub (SExpr.var "a")).sub
          (SExpr.lit 1)))
      ≤ toI (SExpr.evalF gDefs fuel cc (SExpr.var "dim")) := h7
  rw [hs2, toI_intCast, valN_toI vD] at g7
  -- (8) `ppBase + 2^a ≤ cb` — the separation clause added for `MxLC_pure_seq`
  have g8 : toI (SExpr.evalF gDefs fuel cc
        ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a"))))
      ≤ toI (SExpr.evalF gDefs fuel cc (SExpr.var "cb")) := h8
  rw [valN_toI (valN_add _ _ _ _ _ ppBase (2 ^ a) vPB vP2), valN_toI vCB] at g8
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.valN_toI
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.toI_intCast
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.evalF_sub
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_bounds_of_requires


/-! ## §12.  ★★★★★★★★★★ THE WHOLE OBLIGATION, READ FROM THE FILE ON BOTH SIDES.

§10's `lookupPP_row_from_the_parse` takes the parsed BODY but hand-written ℕ bounds.  This is the
version that takes **the parsed `requires` column itself** (`SpecBlock.pre`, i.e. the `requires`
under the block's own binders).  Nothing about the wire layout is asserted in Lean: `hPre` is the
`.prog`'s own text, and §11 is what turns it into the bounds the proof runs on.

Reading it as an English sentence: *if the context describes this call, and the block's own
`requires` holds, then the command that `70_Gidney2025.prog`'s `lookupPP` body elaborates and lowers
to satisfies the block's own `specTriple`.* -/
theorem lookupPP_row_from_the_parsed_spec (F gf : Nat) (c : Ctx) (aenv : ArrEnv) (env : VarEnv)
    (dim a W addrBase ppBase posBase posStride tOff cb : Nat)
    (eA : (GExpr.var "a").eval env aenv = a)
    (eW : (GExpr.var "W").eval env aenv = W)
    (eAB : (GExpr.var "addrBase").eval env aenv = addrBase)
    (ePB : (GExpr.var "ppBase").eval env aenv = ppBase)
    (ePO : (GExpr.var "posBase").eval env aenv = posBase)
    (ePS : (GExpr.var "posStride").eval env aenv = posStride)
    (eTO : (GExpr.var "tOff").eval env aenv = tOff)
    (eCB : (GExpr.var "cb").eval env aenv = cb)
    (hAc : c.lookupVar "a" = ((a : Nat) : ℂ))
    (hWc : c.lookupVar "W" = ((W : Nat) : ℂ))
    (hABc : c.lookupVar "addrBase" = ((addrBase : Nat) : ℂ))
    (hPBc : c.lookupVar "ppBase" = ((ppBase : Nat) : ℂ))
    (hPOc : c.lookupVar "posBase" = ((posBase : Nat) : ℂ))
    (hPSc : c.lookupVar "posStride" = ((posStride : Nat) : ℂ))
    (hTOc : c.lookupVar "tOff" = ((tOff : Nat) : ℂ))
    (hCBc : c.lookupVar "cb" = ((cb : Nat) : ℂ))
    (hDc : c.lookupVar "dim" = ((dim : Nat) : ℂ))
    (hTie : ∀ j, c.lookupArr "Tanf" j = ((arrAt aenv "Tanf" j : Nat) : ℂ))
    (hPre : gLookupPPReq.pre gDefs (F + anfFuel a W (2 ^ a) + 2 + (W + 1)) c) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets aenv (gf + 12) env lookupPPBody).toBaseCom aenv dim env 0 = some C
        ∧ specTriple gLookupPPReq gDefs (F + anfFuel a W (2 ^ a) + 2 + (W + 1)) c dim C := by
  set Fu : Nat := F + anfFuel a W (2 ^ a) + 2 + (W + 1) with hFu
  -- instantiate the block's two binders at `addr = 0`, `y = 0`; the `requires` mentions neither
  set c0 : Ctx := (c.withVar "addr" ((0 : Nat) : ℂ)).withVar "y" ((0 : Nat) : ℂ) with hc0
  have hbA : (0 : Nat) < toN (SExpr.evalF gDefs Fu c ((SExpr.lit 2).pow (SExpr.var "a"))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hAc))]
    exact Nat.one_le_two_pow
  have hbW : (0 : Nat) < toN (SExpr.evalF gDefs Fu (c.withVar "addr" ((0 : Nat) : ℂ))
      ((SExpr.lit 2).pow (SExpr.var "W"))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _
      (by simpa [Ctx.withVar, Ctx.lookupVar] using hWc)))]
    exact Nat.one_le_two_pow
  have hReq0 : SProp'.holds gDefs Fu c0 gLookupPPReq.requires := hPre 0 hbA 0 hbW
  -- the eight parameters survive the two binders
  have l0 : ∀ (nm : String) (v : Nat), ("addr" == nm) = false → ("y" == nm) = false →
      c.lookupVar nm = ((v : Nat) : ℂ) → c0.lookupVar nm = ((v : Nat) : ℂ) := by
    intro nm v h1 h2 h
    rw [hc0]
    show ((List.find? (fun p => p.1 == nm)
        (("y", ((0:Nat):ℂ)) :: ("addr", ((0:Nat):ℂ)) :: c.vars)).map (·.2)).getD 0 = _
    simp only [List.find?_cons, h1, h2, Bool.false_eq_true, if_false]
    exact h
  obtain ⟨ba, bW, bps, bs1, bs2, bd, bcbd, bcb⟩ :=
    lookupPP_bounds_of_requires Fu c0 dim a W addrBase ppBase posBase posStride cb
      (valN_var _ _ _ _ _ (l0 "a" a (by decide) (by decide) hAc))
      (valN_var _ _ _ _ _ (l0 "W" W (by decide) (by decide) hWc))
      (valN_var _ _ _ _ _ (l0 "addrBase" addrBase (by decide) (by decide) hABc))
      (valN_var _ _ _ _ _ (l0 "ppBase" ppBase (by decide) (by decide) hPBc))
      (valN_var _ _ _ _ _ (l0 "posBase" posBase (by decide) (by decide) hPOc))
      (valN_var _ _ _ _ _ (l0 "posStride" posStride (by decide) (by decide) hPSc))
      (valN_var _ _ _ _ _ (l0 "cb" cb (by decide) (by decide) hCBc))
      (valN_var _ _ _ _ _ (l0 "dim" dim (by decide) (by decide) hDc))
      hReq0
  exact ⟨lookupPPCom dim a W addrBase ppBase posBase posStride tOff cb (arrAt aenv "Tanf"),
    lookupPP_lower dim a W addrBase ppBase posBase posStride tOff cb gf aenv env
      eA eW eAB ePB ePO ePS eTO eCB,
    lookupPP_correct F c dim a W addrBase ppBase posBase posStride tOff cb
      (arrAt aenv "Tanf") hAc hWc hABc hPBc hPOc hPSc hTOc hTie ba bps bs1 bs2 bd bcbd bcb⟩

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_row_from_the_parsed_spec


/-! ## §13.  ⚠⚠ THE `requires` COLUMN, PINNED — AND THE CLAUSE I ADDED, JUSTIFIED. -/

/-- the eight conjuncts of `spec lookupPP`'s `requires`, transcribed. -/
def lpRequires : SProp' :=
  (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "a")).and
    ((SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "W")).and
      ((SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "posStride")).and
        ((SProp'.cmp CmpOp.le
            ((SExpr.var "posBase").add ((SExpr.var "posStride").mul (SExpr.var "W")))
            (SExpr.var "addrBase")).and
          ((SProp'.cmp CmpOp.le ((SExpr.var "addrBase").add (SExpr.var "a"))
              (SExpr.var "ppBase")).and
            ((SProp'.cmp CmpOp.le
                ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a")))
                (SExpr.var "dim")).and
              ((SProp'.cmp CmpOp.le
                  ((((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "a"))).sub
                      (SExpr.var "a")).sub (SExpr.lit 1))
                  (SExpr.var "dim")).and
                (SProp'.cmp CmpOp.le
                  ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a")))
                  (SExpr.var "cb"))))))))

/-- ★★★★★ **THE TRANSCRIPTION IS THE FILE.**  Edit `70_Gidney2025.prog`'s `requires` and THIS line
goes red before anything downstream does. -/
theorem lp_requires : gLookupPPReq.requires = lpRequires := rfl

/-- ⚠⚠⚠ **THE SEPARATION CLAUSE IS INDEPENDENT OF THE OTHER SEVEN.**

`ppBase + 2^a ≤ cb` was added to `70_Gidney2025.prog` on 2026-08-30 because `MxLC_pure_seq` needs
it.  This exhibits values satisfying every OTHER conjunct and violating it — so the edit changed the
obligation rather than restating something already there, and a reviewer can see that in one line:
`a = W = posStride = 1`, `posBase = 0`, `addrBase = 1`, `ppBase = 2`, `cb = 0`, `dim = 10`.

★ Without the clause the row is FALSE, not merely unproved: the record band would sit inside the
power-product register, and the release would be measuring wires the table loop still reads. -/
theorem the_separation_clause_is_not_implied :
    ∃ a W addrBase ppBase posBase posStride cb dim : Nat,
      (0 < a ∧ 0 < W ∧ 0 < posStride ∧ posBase + posStride * W ≤ addrBase
        ∧ addrBase + a ≤ ppBase ∧ ppBase + 2 ^ a ≤ dim ∧ cb + (2 ^ a - a - 1) ≤ dim)
      ∧ ¬ (ppBase + 2 ^ a ≤ cb) :=
  ⟨1, 1, 1, 2, 0, 1, 0, 10, by norm_num, by norm_num⟩

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lp_requires
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.the_separation_clause_is_not_implied


/-! ## §14.  ⚠⚠ EVERY COLUMN OF THE PARSED BLOCK, ACCOUNTED FOR.

`SpecBlock` has EIGHT fields.  A row that reads four of them and says nothing about the rest is not
obviously honest — the reader cannot tell whether the other four were discharged, are someone
else's, or were quietly skipped.  So each is pinned by `rfl` and placed:

| column     | where it is discharged |
|------------|------------------------|
| `unit`     | `lp_unit` — it really is `lookupPP` |
| `binders`  | `lp_binders`, consumed by `specTriple_of_basis_mixture` (`∀ addr < 2^a . ∀ y < 2^W`) |
| `requires` | `lp_requires` + `lookupPP_bounds_of_requires` (§11) — every bound the proof runs on |
| `assumes`  | `lp_assumes`, and `hbasis` computes the basis state it prepares |
| `ensures`  | `lp_ensures`, and §7's three bands are exactly its three writer cells |
| `outcomes` | `lp_outcomes` — the block declares `none`, and `specTriple` does not read this column at all (see memory `outcomes-column-exists-but-is-not-folded-into-spectriple`). `lookupPP` is a sub-unit; the measured-outcome claim lives at `gidney2025`. |
| `resource` | NOT this row's: the Gidney resource lane proves it (77/77 corpus-wide, `Resource/Leaves.lean`'s `lookupPPCost`). `specTriple` and `specCostOK` are different conjuncts of `specSat`. |
| `qWidth`   | `lp_qWidth` — see the ⚠ below. |

⚠⚠ **`qWidth` IS `ppBase + 2^a`, AND THAT IS *NOT* THIS UNIT'S RECORD BASE.**  `SpecBlock.qWidth`'s
docstring reads it as the record base (`c[j]` is wire `qWidth + j`), which is the TOP-LEVEL
convention (`program[q: rec + n, c: n]`).  For `lookupPP` the record base is the FORMAL `cb` — the
artifact says so itself, in the comment above the gadget: *"its base was `ppBase` — a QUBIT base —
and every caller inherited it. `cb` is now a formal (§9.6: a gadget's record base is SUPPLIED BY
THE CALLER)"*.  The two readings never collide here because `lookupPP`'s `assumes`/`ensures` name
**no `Space.c` band at all**, so nothing in this row resolves a `c[j]`.  ★ A caller that DOES read
this unit's record band through `c[j]` would need `cb = ppBase + 2^a`; the block only requires
`ppBase + 2^a ≤ cb`.  That gap is REAL and is recorded here rather than closed by inventing an
equality the file does not state. -/

theorem lp_unit : gLookupPPReq.unit = "lookupPP" := rfl

theorem lp_outcomes : gLookupPPReq.outcomes = Outcomes.none := rfl

theorem lp_qWidth : gLookupPPReq.qWidth
    = some ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a"))) := rfl

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lp_unit
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lp_outcomes
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lp_qWidth

end FormalRV.Audit.Gidney2025.LookupPP
