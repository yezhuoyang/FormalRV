/-
  FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Correctness
  ==============================================================================
  FULL-OBJECT semantic correctness of the real `splitLookup6Padded` circuit.

    • §1  Output-wire target membership + per-stage output action (constant / one-sided / cross).
    • §2  The generic fold-word lemma + the write-fold output actions.
    • §3  `constAction` + composed preservation of address / product / scratch wires through the
          write prefix.
    • §4  `splitLookup6Action` (the 8-fold composition) and the LITERAL full-object channel
          `splitLookup6Padded_channel`: `c_eval (L.splitLookup6Padded T) |f₁⟩⟨f₂| = |action f₁⟩⟨action f₂|`.
    • §5  The output-bit XOR reduction: `word j` is XORed by `(T (decodeReg L.addrPos 6 f)).testBit j`.
    • §6  The five-point ledger on both branches + initialization/non-vacuity corollaries.

  No `sorry`/`admit`/`native_decide`/new axiom.  `#verify_clean`-gated.  Arithmetic module — imports
  NO Audit module.
-/
import FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Supports
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.PowerProductLookup

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Resource
open FormalRV.Shor.MeasuredANDUncompute FormalRV.Shor.MeasuredStageCoherence
open FormalRV.BQAlgo FormalRV.Shor.WindowedCircuit FormalRV.Arithmetic Matrix
open SplitLookup6Layout

local instance : Std.Commutative (· && ·) := ⟨Bool.and_comm⟩
local instance : Std.Associative (· && ·) := ⟨Bool.and_assoc⟩

variable {dim W : Nat} (L : SplitLookup6Layout dim W)

/-! ## §1.  Output-wire target membership + per-stage output actions. -/

/-- **1A. Exact output-wire target membership.** -/
theorem word_mem_wordTargets_iff (T : Nat → Nat) (S : Finset (Fin 6)) (j : Fin W) :
    L.word j ∈ L.wordTargets T S ↔ (coefficientWord T S).testBit j = true := by
  rw [wordTargets, mem_wordCnotsAt]
  constructor
  · rintro ⟨k, hk, hbit, heq⟩
    have : L.word ⟨k, hk⟩ = L.word j := by simpa [wordPos, hk] using heq.symm
    have hkj : (⟨k, hk⟩ : Fin W) = j := L.word_inj this
    rw [← Fin.val_eq_val] at hkj; simpa [← hkj] using hbit
  · intro hbit; exact ⟨j, j.isLt, by simpa using hbit, by simp [wordPos, j.isLt]⟩

/-- **1B. One-sided stage output action** (control not among its targets). -/
theorem oneSidedPhi_word (T : Nat → Nat) (m : Nat × Finset (Fin 6)) (g : Nat → Bool) (j : Fin W)
    (hctrl : m.1 ∉ L.wordTargets T m.2) :
    oneSidedPhi L T m g (L.word j) = xor (g (L.word j)) (g m.1 && (coefficientWord T m.2).testBit j) := by
  unfold oneSidedPhi
  by_cases hmem : L.word j ∈ L.wordTargets T m.2
  · rw [Lookup.cnot_layer_post_state_at m.1 _ L.wordTargets_nodup hctrl g _ hmem,
        (word_mem_wordTargets_iff L T m.2 j).mp hmem]; simp
  · rw [Lookup.cnot_layer_post_state_frame m.1 _ g _ hmem]
    have : (coefficientWord T m.2).testBit j = false := by
      by_contra h; exact hmem ((word_mem_wordTargets_iff L T m.2 j).mpr (by simpa using h))
    rw [this]; simp

/-- **1B. Cross stage output action.** -/
theorem crossPhi_word (T : Nat → Nat) (p : (Nat × Finset (Fin 6)) × (Nat × Finset (Fin 6)))
    (g : Nat → Bool) (j : Fin W) :
    crossPhi L T p g (L.word j)
      = xor (g (L.word j)) ((g p.1.1 && g p.2.1) && (coefficientWord T (p.1.2 ∪ p.2.2)).testBit j) := by
  unfold crossPhi multiTargetResult
  rw [if_neg (L.word_ne_scratch j)]
  by_cases hmem : L.word j ∈ L.wordTargets T (p.1.2 ∪ p.2.2)
  · rw [if_pos hmem, (word_mem_wordTargets_iff L T _ j).mp hmem]; simp
  · rw [if_neg hmem]
    have : (coefficientWord T (p.1.2 ∪ p.2.2)).testBit j = false := by
      by_contra h; exact hmem ((word_mem_wordTargets_iff L T _ j).mpr (by simpa using h))
    rw [this]; simp

/-- **1B. Constant write output action.** -/
theorem constWrite_word (T : Nat → Nat) (g : Nat → Bool) (j : Fin W) :
    Lookup.x_flip_post_state (L.wordTargets T ∅) g (L.word j)
      = xor (g (L.word j)) ((coefficientWord T ∅).testBit j) := by
  by_cases hmem : L.word j ∈ L.wordTargets T ∅
  · rw [Lookup.x_flip_post_state_at _ L.wordTargets_nodup g _ hmem,
        (word_mem_wordTargets_iff L T ∅ j).mp hmem]; simp
  · rw [Lookup.x_flip_post_state_frame _ g _ hmem]
    have : (coefficientWord T ∅).testBit j = false := by
      by_contra h; exact hmem ((word_mem_wordTargets_iff L T ∅ j).mpr (by simpa using h))
    rw [this]; simp

/-! ## §2.  The generic fold-word lemma. -/

/-- **1C. Fold-word.**  A `List.foldl` of write stages — each preserving the control wires
    (`isCtrl`) and toggling `wj` by `tog a` given agreement with `f` on the controls — toggles `wj`
    by the XOR of all `tog a`. -/
theorem foldl_word_xor {α : Type*} (φ : α → (Nat → Bool) → (Nat → Bool)) (wj : Nat)
    (isCtrl : Nat → Prop) (f : Nat → Bool) (tog : α → Bool) (items : List α)
    (hpres : ∀ a ∈ items, ∀ g : Nat → Bool, ∀ c, isCtrl c → φ a g c = g c)
    (hact : ∀ a ∈ items, ∀ g : Nat → Bool, (∀ c, isCtrl c → g c = f c) → φ a g wj = xor (g wj) (tog a)) :
    ∀ (g : Nat → Bool), (∀ c, isCtrl c → g c = f c) →
      items.foldl (fun g' a => φ a g') g wj = xor (g wj) ((items.map tog).foldr xor false) := by
  induction items with
  | nil => intro g _; simp
  | cons a rest ih =>
      intro g hg
      rw [List.foldl_cons, List.map_cons, List.foldr_cons]
      rw [ih (fun a' ha' => hpres a' (List.mem_cons_of_mem a ha'))
            (fun a' ha' => hact a' (List.mem_cons_of_mem a ha'))
            (φ a g) (fun c hc => by rw [hpres a (List.mem_cons_self ..) g c hc]; exact hg c hc),
          hact a (List.mem_cons_self ..) g hg]
      cases (g wj) <;> cases (tog a) <;> cases ((rest.map tog).foldr xor false) <;> rfl

/-! ## §3.  `constAction` + composed preservation through the write prefix. -/

/-- The classical action of the constant write (`x_flip` of the ∅-coefficient word).  (`reducible`
    so it unfolds during `rw`-unification against the raw form the constant-write channel produces.) -/
@[reducible] def constAction (T : Nat → Nat) (f : Nat → Bool) : Nat → Bool :=
  Lookup.x_flip_post_state (L.wordTargets T ∅) f

theorem constAction_frame (T f x) (hx : x ∉ L.wordTargets T ∅) : constAction L T f x = f x :=
  Lookup.x_flip_post_state_frame _ f x hx
theorem constAction_addr (T f) (i : Fin 6) : constAction L T f (L.addr i) = f (L.addr i) :=
  constAction_frame L T f _ (addr_notMem_wordTargets L T ∅ i)
theorem constAction_prod (T f) (k : Fin 8) : constAction L T f (L.prod k) = f (L.prod k) :=
  constAction_frame L T f _ (prod_notMem_wordTargets L T ∅ k)
theorem constAction_scratch (T f) : constAction L T f L.scratch = f L.scratch :=
  constAction_frame L T f _ (scratch_notMem_wordTargets L T ∅)

/-- The pre-cleanup write state (products then const/low/high/cross writes). -/
@[reducible] noncomputable def writeState (T : Nat → Nat) (f : Nat → Bool) : Nat → Bool :=
  crossAction L T (highOnlyAction L T (lowOnlyAction L T (constAction L T (highProdAction L (lowProdAction L f)))))

/-- Address wires are preserved through the whole write prefix. -/
theorem writeState_addr (T f) (i : Fin 6) : writeState L T f (L.addr i) = f (L.addr i) := by
  rw [writeState, crossAction_addr, highOnlyAction_addr, lowOnlyAction_addr, constAction_addr,
      highProdAction_addr, lowProdAction_addr]
/-- Low product wires (prod 0..3) survive the prefix holding their low conjunctions. -/
theorem writeState_prod_low (T f) (k : Fin 8) (hk : k.val < 4) :
    writeState L T f (L.prod k) = lowProdAction L f (L.prod k) := by
  rw [writeState, crossAction_prod, highOnlyAction_prod, lowOnlyAction_prod, constAction_prod,
      highProdAction_lowProd L (lowProdAction L f) hk]
/-- High product wires (prod 4..7) survive the prefix holding their high conjunctions. -/
theorem writeState_prod_high (T f) (k : Fin 8) (hk : 4 ≤ k.val) :
    writeState L T f (L.prod k) = highProdAction L (lowProdAction L f) (L.prod k) := by
  rw [writeState, crossAction_prod, highOnlyAction_prod, lowOnlyAction_prod, constAction_prod]

/-- The explicit product VALUES held in the pre-cleanup write state. -/
theorem writeState_p0 (T f) : writeState L T f (L.prod 0) = (f (L.addr 0) && f (L.addr 1)) := by
  rw [writeState_prod_low L T f 0 (by decide), lowProdAction_p0]
theorem writeState_p1 (T f) : writeState L T f (L.prod 1) = (f (L.addr 0) && f (L.addr 2)) := by
  rw [writeState_prod_low L T f 1 (by decide), lowProdAction_p1]
theorem writeState_p2 (T f) : writeState L T f (L.prod 2) = (f (L.addr 1) && f (L.addr 2)) := by
  rw [writeState_prod_low L T f 2 (by decide), lowProdAction_p2]
theorem writeState_p3 (T f) : writeState L T f (L.prod 3) = ((f (L.addr 0) && f (L.addr 1)) && f (L.addr 2)) := by
  rw [writeState_prod_low L T f 3 (by decide), lowProdAction_p3]
theorem writeState_p4 (T f) : writeState L T f (L.prod 4) = (f (L.addr 3) && f (L.addr 4)) := by
  rw [writeState_prod_high L T f 4 (by decide), highProdAction_p4, lowProdAction_addr, lowProdAction_addr]
theorem writeState_p5 (T f) : writeState L T f (L.prod 5) = (f (L.addr 3) && f (L.addr 5)) := by
  rw [writeState_prod_high L T f 5 (by decide), highProdAction_p5, lowProdAction_addr, lowProdAction_addr]
theorem writeState_p6 (T f) : writeState L T f (L.prod 6) = (f (L.addr 4) && f (L.addr 5)) := by
  rw [writeState_prod_high L T f 6 (by decide), highProdAction_p6, lowProdAction_addr, lowProdAction_addr]
theorem writeState_p7 (T f) : writeState L T f (L.prod 7) = ((f (L.addr 3) && f (L.addr 4)) && f (L.addr 5)) := by
  rw [writeState_prod_high L T f 7 (by decide), highProdAction_p7, lowProdAction_addr, lowProdAction_addr,
      lowProdAction_addr]

/-! ## §4.  `splitLookup6Action` + the LITERAL full-object channel. -/

/-- **★ The full classical action of `splitLookup6Padded`** — the eight component actions composed
    in circuit order. -/
@[reducible] noncomputable def splitLookup6Action (T : Nat → Nat) (f : Nat → Bool) : Nat → Bool :=
  cleanupLowAction L (cleanupHighAction L (writeState L T f))

/-- `cleanupHighProducts` preserves the low product wires (holding their low conjunctions). -/
theorem cleanupHigh_ws_p0 (T f) : cleanupHighAction L (writeState L T f) (L.prod 0) = (f (L.addr 0) && f (L.addr 1)) := by
  rw [cleanupHighAction_frame L _ _ (prodNeProd L (by decide)) (prodNeProd L (by decide))
    (prodNeProd L (by decide)) (prodNeProd L (by decide)), writeState_p0]
theorem cleanupHigh_ws_p1 (T f) : cleanupHighAction L (writeState L T f) (L.prod 1) = (f (L.addr 0) && f (L.addr 2)) := by
  rw [cleanupHighAction_frame L _ _ (prodNeProd L (by decide)) (prodNeProd L (by decide))
    (prodNeProd L (by decide)) (prodNeProd L (by decide)), writeState_p1]
theorem cleanupHigh_ws_p2 (T f) : cleanupHighAction L (writeState L T f) (L.prod 2) = (f (L.addr 1) && f (L.addr 2)) := by
  rw [cleanupHighAction_frame L _ _ (prodNeProd L (by decide)) (prodNeProd L (by decide))
    (prodNeProd L (by decide)) (prodNeProd L (by decide)), writeState_p2]
theorem cleanupHigh_ws_p3 (T f) : cleanupHighAction L (writeState L T f) (L.prod 3) = ((f (L.addr 0) && f (L.addr 1)) && f (L.addr 2)) := by
  rw [cleanupHighAction_frame L _ _ (prodNeProd L (by decide)) (prodNeProd L (by decide))
    (prodNeProd L (by decide)) (prodNeProd L (by decide)), writeState_p3]
theorem cleanupHigh_ws_addr (T f) (i : Fin 6) : cleanupHighAction L (writeState L T f) (L.addr i) = f (L.addr i) := by
  rw [cleanupHighAction_frame L _ _ (L.addr_ne_prod i 4) (L.addr_ne_prod i 5) (L.addr_ne_prod i 6)
    (L.addr_ne_prod i 7), writeState_addr]

/-- **★★ (PHASE 2) THE LITERAL FULL-OBJECT CHANNEL.**  On any off-diagonal `|f₁⟩⟨f₂|` with all eight
    product wires and the scratch initially `false` on both branches, `c_eval (L.splitLookup6Padded T)`
    equals the outer product of `splitLookup6Action` on the two branches — obtained by composing the
    EIGHT existing component channel theorems via `c_eval_useq`, every intermediate precondition
    discharged from the product-control and preservation theorems. -/
theorem splitLookup6Padded_channel (T : Nat → Nat) (f₁ f₂ : Nat → Bool)
    (hp₁ : ∀ k : Fin 8, f₁ (L.prod k) = false) (hs₁ : f₁ L.scratch = false)
    (hp₂ : ∀ k : Fin 8, f₂ (L.prod k) = false) (hs₂ : f₂ L.scratch = false) :
    c_eval (L.splitLookup6Padded T) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (splitLookup6Action L T f₁) * (f_to_vec dim (splitLookup6Action L T f₂))ᴴ := by
  have hdim : 0 < dim := lt_of_le_of_lt (Nat.zero_le _) L.scratch_lt
  -- scratch preservation through products + const/low/high writes (for the cross precond)
  have hsc : ∀ (f : Nat → Bool), f L.scratch = false →
      highOnlyAction L T (lowOnlyAction L T (constAction L T (highProdAction L (lowProdAction L f)))) L.scratch = false := by
    intro f hf
    rw [highOnlyAction_scratch, lowOnlyAction_scratch, constAction_scratch, highProdAction_scratch,
        lowProdAction_scratch]; exact hf
  -- high product conjunctions in the pre-cleanup-high state (for the cleanupHigh precond)
  have hch : ∀ (f : Nat → Bool),
      writeState L T f (L.prod 4) = (writeState L T f (L.addr 3) && writeState L T f (L.addr 4))
      ∧ writeState L T f (L.prod 5) = (writeState L T f (L.addr 3) && writeState L T f (L.addr 5))
      ∧ writeState L T f (L.prod 6) = (writeState L T f (L.addr 4) && writeState L T f (L.addr 5))
      ∧ writeState L T f (L.prod 7) = (writeState L T f (L.prod 4) && writeState L T f (L.addr 5)) :=
    fun f => ⟨by rw [writeState_p4, writeState_addr, writeState_addr],
              by rw [writeState_p5, writeState_addr, writeState_addr],
              by rw [writeState_p6, writeState_addr, writeState_addr],
              by rw [writeState_p7, writeState_p4, writeState_addr]⟩
  -- low product conjunctions after cleanupHigh (which preserves prod 0..3)
  have hcl : ∀ (f : Nat → Bool),
      cleanupHighAction L (writeState L T f) (L.prod 0) = (cleanupHighAction L (writeState L T f) (L.addr 0) && cleanupHighAction L (writeState L T f) (L.addr 1))
      ∧ cleanupHighAction L (writeState L T f) (L.prod 1) = (cleanupHighAction L (writeState L T f) (L.addr 0) && cleanupHighAction L (writeState L T f) (L.addr 2))
      ∧ cleanupHighAction L (writeState L T f) (L.prod 2) = (cleanupHighAction L (writeState L T f) (L.addr 1) && cleanupHighAction L (writeState L T f) (L.addr 2))
      ∧ cleanupHighAction L (writeState L T f) (L.prod 3) = (cleanupHighAction L (writeState L T f) (L.prod 0) && cleanupHighAction L (writeState L T f) (L.addr 2)) :=
    fun f => ⟨by rw [cleanupHigh_ws_p0, cleanupHigh_ws_addr, cleanupHigh_ws_addr],
              by rw [cleanupHigh_ws_p1, cleanupHigh_ws_addr, cleanupHigh_ws_addr],
              by rw [cleanupHigh_ws_p2, cleanupHigh_ws_addr, cleanupHigh_ws_addr],
              by rw [cleanupHigh_ws_p3, cleanupHigh_ws_p0, cleanupHigh_ws_addr]⟩
  simp only [SplitLookup6Layout.splitLookup6Padded]
  rw [c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq,
      computeLowProducts_channel L f₁ f₂ (hp₁ 0) (hp₁ 1) (hp₁ 2) (hp₁ 3) (hp₂ 0) (hp₂ 1) (hp₂ 2) (hp₂ 3),
      computeHighProducts_channel L (lowProdAction L f₁) (lowProdAction L f₂)
        (by rw [lowProdAction_highProd L f₁ (by decide : 4 ≤ (4:Fin 8).val)]; exact hp₁ 4)
        (by rw [lowProdAction_highProd L f₁ (by decide : 4 ≤ (5:Fin 8).val)]; exact hp₁ 5)
        (by rw [lowProdAction_highProd L f₁ (by decide : 4 ≤ (6:Fin 8).val)]; exact hp₁ 6)
        (by rw [lowProdAction_highProd L f₁ (by decide : 4 ≤ (7:Fin 8).val)]; exact hp₁ 7)
        (by rw [lowProdAction_highProd L f₂ (by decide : 4 ≤ (4:Fin 8).val)]; exact hp₂ 4)
        (by rw [lowProdAction_highProd L f₂ (by decide : 4 ≤ (5:Fin 8).val)]; exact hp₂ 5)
        (by rw [lowProdAction_highProd L f₂ (by decide : 4 ≤ (6:Fin 8).val)]; exact hp₂ 6)
        (by rw [lowProdAction_highProd L f₂ (by decide : 4 ≤ (7:Fin 8).val)]; exact hp₂ 7),
      constantWrite_channel L hdim,
      lowOnlyWrites_channel L hdim,
      highOnlyWrites_channel L hdim,
      crossWritesPadded_channel L T _ _ (hsc f₁ hs₁) (hsc f₂ hs₂),
      cleanupHighProducts_channel L _ _ (hch f₁).1 (hch f₁).2.1 (hch f₁).2.2.1 (hch f₁).2.2.2
        (hch f₂).1 (hch f₂).2.1 (hch f₂).2.2.1 (hch f₂).2.2.2,
      cleanupLowProducts_channel L _ _ (hcl f₁).1 (hcl f₁).2.1 (hcl f₁).2.2.1 (hcl f₁).2.2.2
        (hcl f₂).1 (hcl f₂).2.1 (hcl f₂).2.2.1 (hcl f₂).2.2.2]

/-! ## §5.  Ledger points (2)-(5): address / product / scratch / unrelated wires. -/

/-- **(2) Address wires are preserved.** -/
theorem splitLookup6Action_addr (T f) (i : Fin 6) : splitLookup6Action L T f (L.addr i) = f (L.addr i) := by
  rw [splitLookup6Action,
      cleanupLowAction_frame L _ _ (L.addr_ne_prod i 0) (L.addr_ne_prod i 1) (L.addr_ne_prod i 2) (L.addr_ne_prod i 3),
      cleanupHighAction_frame L _ _ (L.addr_ne_prod i 4) (L.addr_ne_prod i 5) (L.addr_ne_prod i 6) (L.addr_ne_prod i 7),
      writeState_addr]

/-- **(3) All eight product wires are cleared.** -/
theorem splitLookup6Action_prod (T f) (k : Fin 8) : splitLookup6Action L T f (L.prod k) = false := by
  rw [splitLookup6Action]
  fin_cases k
  · exact cleanupLowAction_p0 L _
  · exact cleanupLowAction_p1 L _
  · exact cleanupLowAction_p2 L _
  · exact cleanupLowAction_p3 L _
  · rw [cleanupLowAction_frame L _ _ (prodNeProd L (by decide)) (prodNeProd L (by decide))
      (prodNeProd L (by decide)) (prodNeProd L (by decide))]; exact cleanupHighAction_p4 L _
  · rw [cleanupLowAction_frame L _ _ (prodNeProd L (by decide)) (prodNeProd L (by decide))
      (prodNeProd L (by decide)) (prodNeProd L (by decide))]; exact cleanupHighAction_p5 L _
  · rw [cleanupLowAction_frame L _ _ (prodNeProd L (by decide)) (prodNeProd L (by decide))
      (prodNeProd L (by decide)) (prodNeProd L (by decide))]; exact cleanupHighAction_p6 L _
  · rw [cleanupLowAction_frame L _ _ (prodNeProd L (by decide)) (prodNeProd L (by decide))
      (prodNeProd L (by decide)) (prodNeProd L (by decide))]; exact cleanupHighAction_p7 L _

/-- **(4) The shared scratch is cleared** (given it was clean initially). -/
theorem splitLookup6Action_scratch (T f) (hs : f L.scratch = false) : splitLookup6Action L T f L.scratch = false := by
  have hpre : highOnlyAction L T (lowOnlyAction L T (constAction L T (highProdAction L (lowProdAction L f)))) L.scratch = false := by
    rw [highOnlyAction_scratch, lowOnlyAction_scratch, constAction_scratch, highProdAction_scratch,
        lowProdAction_scratch]; exact hs
  rw [splitLookup6Action,
      cleanupLowAction_frame L _ _ (L.prod_ne_scratch 0).symm (L.prod_ne_scratch 1).symm (L.prod_ne_scratch 2).symm (L.prod_ne_scratch 3).symm,
      cleanupHighAction_frame L _ _ (L.prod_ne_scratch 4).symm (L.prod_ne_scratch 5).symm (L.prod_ne_scratch 6).symm (L.prod_ne_scratch 7).symm]
  exact crossAction_scratch L T _ hpre

/-- Write-fold preservation of a wire off the output register (+ scratch for the cross fold). -/
theorem crossAction_unrelated (T f x) (hsc : x ≠ L.scratch) (hxt : ∀ S, x ∉ L.wordTargets T S) :
    crossAction L T f x = f x :=
  foldl_frame (fun p g => crossPhi L T p g) x (crossIdx L) f
    (fun p _ g => crossPhi_frame L T p g x hsc (hxt (p.1.2 ∪ p.2.2)))
theorem lowOnlyAction_unrelated (T f x) (hxt : ∀ S, x ∉ L.wordTargets T S) : lowOnlyAction L T f x = f x :=
  foldl_frame (fun m g => oneSidedPhi L T m g) x L.lowMonos f (fun m _ g => oneSidedPhi_frame L T m g x (hxt m.2))
theorem highOnlyAction_unrelated (T f x) (hxt : ∀ S, x ∉ L.wordTargets T S) : highOnlyAction L T f x = f x :=
  foldl_frame (fun m g => oneSidedPhi L T m g) x L.highMonos f (fun m _ g => oneSidedPhi_frame L T m g x (hxt m.2))

/-- **(5) Every wire outside the output/product/scratch families is preserved.** -/
theorem splitLookup6Action_unrelated (T f) (x : Nat)
    (hw : ∀ i : Fin W, x ≠ L.word i) (hp : ∀ k : Fin 8, x ≠ L.prod k) (hsc : x ≠ L.scratch) :
    splitLookup6Action L T f x = f x := by
  have hxt : ∀ S, x ∉ L.wordTargets T S := by
    intro S hmem; obtain ⟨i, hi⟩ := L.mem_wordTargets hmem; exact (hw i) hi
  unfold splitLookup6Action writeState
  rw [cleanupLowAction_frame L _ _ (hp 0) (hp 1) (hp 2) (hp 3),
      cleanupHighAction_frame L _ _ (hp 4) (hp 5) (hp 6) (hp 7),
      crossAction_unrelated L T _ x hsc hxt,
      highOnlyAction_unrelated L T _ x hxt,
      lowOnlyAction_unrelated L T _ x hxt,
      constAction_frame L T _ _ (hxt ∅),
      highProdAction_frame L _ _ (hp 4) (hp 5) (hp 6) (hp 7),
      lowProdAction_frame L _ _ (hp 0) (hp 1) (hp 2) (hp 3)]

end FormalRV.Arithmetic.PowerProductLookup

/-!
  ## ANTI-CHEAT GATE — axiom-clean (⊆ {propext, Classical.choice, Quot.sound}).
-/
#verify_clean FormalRV.Arithmetic.PowerProductLookup.word_mem_wordTargets_iff
#verify_clean FormalRV.Arithmetic.PowerProductLookup.oneSidedPhi_word
#verify_clean FormalRV.Arithmetic.PowerProductLookup.crossPhi_word
#verify_clean FormalRV.Arithmetic.PowerProductLookup.foldl_word_xor
#verify_clean FormalRV.Arithmetic.PowerProductLookup.splitLookup6Padded_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.splitLookup6Action_addr
#verify_clean FormalRV.Arithmetic.PowerProductLookup.splitLookup6Action_prod
#verify_clean FormalRV.Arithmetic.PowerProductLookup.splitLookup6Action_scratch
#verify_clean FormalRV.Arithmetic.PowerProductLookup.splitLookup6Action_unrelated
