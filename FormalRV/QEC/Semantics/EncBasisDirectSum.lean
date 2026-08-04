/-
  FormalRV.QEC.Semantics.EncBasisDirectSum
  ────────────────────────────────────────
  **★★★ THE ENCODING SCALES BY A PRESERVATION THEOREM, NOT BY A BIGGER COMPUTATION.**

  `SimSquare` needs an `EncBasis` satisfying `Wf` (shaped, dual) and `Compat` (orthogonal to the
  code's checks).  At one `[[15,3,·]]` block those are `decide`-able.  At the seven blocks a
  21-qubit logical register needs they are not: the composite is `[[105,21,·]]`, its duality check
  is 441 inner products over 105-bit vectors, and `Dual` is a recursive `Prop` with no `Decidable`
  instance to begin with.

  So the composite is not checked — it is DERIVED.  `Wf`, `Dual` and `Compat` are all preserved by
  `CSSCode.directSum`, hence by an `m`-fold block sum, at EVERY `m`.  The seven-block Shor layout
  then costs one instantiation, and so would seventy.

  ★ This is the `ls-scalability-is-a-preservation-theorem` shape: induct on the CONSTRUCTOR, never
  on the instance.  Nothing below evaluates a 105-qubit code.

  The whole content is four `gf2dot` facts about padded vectors — same-block pairing survives,
  cross-block pairing vanishes — and everything else is bookkeeping.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.SimSquareControls
import FormalRV.QEC.CodeBuilders
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.DS

open FormalRV.Framework.LDPC
open FormalRV.Framework.PauliSem
open FormalRV.Framework.PPMOp
open FormalRV.QEC
open FormalRV.QEC.LogicalFinder
open FormalRV.QEC.Codes.LP.Basis
open FormalRV.QEC.Sym
open FormalRV.QEC.Semantics.Enc
open FormalRV.QEC.Semantics.Sim

/-! ## §1. The GF(2) form splits along a block boundary. -/

/-- **THE SPLITTING LAW.**  With the left halves aligned, the form is the XOR of the two blocks'
forms.  Everything in §2 and §3 is this plus `gf2dot_zero_vec_*`. -/
theorem gf2dot_append : ∀ (a b p q : BoolVec), a.length = b.length →
    gf2dot (a ++ p) (b ++ q) = (gf2dot a b != gf2dot p q)
  | [], [], p, q, _ => by
      show gf2dot p q = (gf2dot ([] : BoolVec) [] != gf2dot p q)
      cases gf2dot p q <;> rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, b :: bs, p, q, h => by
      show gf2dot (a :: (as ++ p)) (b :: (bs ++ q)) = _
      rw [gf2dot_cons, gf2dot_append as bs p q (by simpa using h), gf2dot_cons]
      cases a <;> cases b <;> cases gf2dot as bs <;> cases gf2dot p q <;> rfl

/-- Same-block pairing survives zero-padding on the right. -/
theorem gf2dot_pad_right (a b : BoolVec) (m : Nat) (h : a.length = b.length) :
    gf2dot (a ++ zero_vec m) (b ++ zero_vec m) = gf2dot a b := by
  rw [gf2dot_append a b _ _ h, gf2dot_zero_vec_left]
  cases gf2dot a b <;> rfl

/-- Same-block pairing survives zero-padding on the left. -/
theorem gf2dot_pad_left (a b : BoolVec) (m : Nat) :
    gf2dot (zero_vec m ++ a) (zero_vec m ++ b) = gf2dot a b := by
  rw [gf2dot_append _ _ a b (by simp [zero_vec]), gf2dot_zero_vec_left]
  cases gf2dot a b <;> rfl

/-- **CROSS-BLOCK PAIRING VANISHES** — the fact that makes distinct blocks independent. -/
theorem gf2dot_cross (a r : BoolVec) (m₁ m₂ : Nat) (ha : a.length = m₁) :
    gf2dot (a ++ zero_vec m₂) (zero_vec m₁ ++ r) = false := by
  rw [gf2dot_append a (zero_vec m₁) _ _ (by simp [zero_vec, ha]),
      gf2dot_zero_vec_right, gf2dot_zero_vec_left]
  rfl

/-- ...and in the other order. -/
theorem gf2dot_cross' (r a : BoolVec) (m₁ m₂ : Nat) (ha : a.length = m₁) :
    gf2dot (zero_vec m₁ ++ r) (a ++ zero_vec m₂) = false := by
  rw [gf2dot_comm]
  exact gf2dot_cross a r m₁ m₂ ha

/-! ## §2. ★ DUALITY UNDER PADDING AND APPENDING. -/

/-- Duality survives any row map that preserves the form on rows of the right width. -/
theorem Dual_map (f : BoolVec → BoolVec) (n : Nat)
    (hf : ∀ a b : BoolVec, a.length = n → b.length = n → gf2dot (f a) (f b) = gf2dot a b) :
    ∀ (X Z : BoolMat), (∀ r ∈ X, r.length = n) → (∀ r ∈ Z, r.length = n) →
      Dual X Z → Dual (X.map f) (Z.map f)
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, _, hD => hD.elim
  | _ :: _, [], _, _, hD => hD.elim
  | x :: X, z :: Z, hX, hZ, hD => by
      obtain ⟨hxz, hxZ, hXz, hD'⟩ := hD
      have hxn : x.length = n := hX x (List.mem_cons_self ..)
      have hzn : z.length = n := hZ z (List.mem_cons_self ..)
      have hX' : ∀ r ∈ X, r.length = n := fun r hr => hX r (List.mem_cons_of_mem _ hr)
      have hZ' : ∀ r ∈ Z, r.length = n := fun r hr => hZ r (List.mem_cons_of_mem _ hr)
      refine ⟨by rw [hf x z hxn hzn]; exact hxz, ?_, ?_, Dual_map f n hf X Z hX' hZ' hD'⟩
      · intro z' hz'
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz'
        rw [hf x w hxn (hZ' w hw)]
        exact hxZ w hw
      · intro x' hx'
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx'
        rw [hf w z (hX' w hw) hzn]
        exact hXz w hw

/-- **★★ DUALITY IS PRESERVED BY APPENDING**, given the two cross-orthogonality conditions. -/
theorem Dual_append : ∀ (A C B D : BoolMat), Dual A C → Dual B D →
    (∀ x ∈ A, ∀ d ∈ D, gf2dot x d = false) →
    (∀ b ∈ B, ∀ c ∈ C, gf2dot b c = false) →
    Dual (A ++ B) (C ++ D)
  | [], [], B, D, _, hBD, _, _ => hBD
  | [], _ :: _, _, _, hAC, _, _, _ => hAC.elim
  | _ :: _, [], _, _, hAC, _, _, _ => hAC.elim
  | x :: A, c :: C, B, D, hAC, hBD, h1, h2 => by
      obtain ⟨hxc, hxC, hAc, hAC'⟩ := hAC
      refine ⟨hxc, ?_, ?_, ?_⟩
      · intro z' hz'
        rcases List.mem_append.mp hz' with h | h
        · exact hxC z' h
        · exact h1 x (List.mem_cons_self ..) z' h
      · intro x' hx'
        rcases List.mem_append.mp hx' with h | h
        · exact hAc x' h
        · exact h2 x' h c (List.mem_cons_self ..)
      · exact Dual_append A C B D hAC' hBD
          (fun a ha d hd => h1 a (List.mem_cons_of_mem _ ha) d hd)
          (fun b hb c' hc' => h2 b hb c' (List.mem_cons_of_mem _ hc'))

/-! ## §3. ★★★ THE DIRECT SUM OF TWO ENCODING BASES. -/

/-- Block-diagonal direct sum of encoding bases, matching `CSSCode.directSum`'s padding exactly:
the first block's rows padded on the right, the second block's on the left. -/
def EncBasis.directSum (n₁ n₂ : Nat) (B₁ B₂ : EncBasis) : EncBasis :=
  { X := B₁.X.map (fun r => r ++ zero_vec n₂) ++ B₂.X.map (fun r => zero_vec n₁ ++ r)
    Z := B₁.Z.map (fun r => r ++ zero_vec n₂) ++ B₂.Z.map (fun r => zero_vec n₁ ++ r) }

/-- **★★★ WELL-FORMEDNESS AND DUALITY SURVIVE THE DIRECT SUM.** -/
theorem EncBasis.directSum_wf {B₁ B₂ : EncBasis} {n₁ n₂ k₁ k₂ : Nat}
    (h₁ : B₁.Wf n₁ k₁) (h₂ : B₂.Wf n₂ k₂) :
    (EncBasis.directSum n₁ n₂ B₁ B₂).Wf (n₁ + n₂) (k₁ + k₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with h | h <;> obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    · rw [List.length_append, h₁.xrows s hs]; simp [zero_vec]
    · rw [List.length_append, h₂.xrows s hs]; simp [zero_vec]
  · intro r hr
    rcases List.mem_append.mp hr with h | h <;> obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    · rw [List.length_append, h₁.zrows s hs]; simp [zero_vec]
    · rw [List.length_append, h₂.zrows s hs]; simp [zero_vec]
  · simp only [EncBasis.directSum, List.length_append, List.length_map, h₁.xlen, h₂.xlen]
  · simp only [EncBasis.directSum, List.length_append, List.length_map, h₁.zlen, h₂.zlen]
  · refine Dual_append _ _ _ _ ?_ ?_ ?_ ?_
    · exact Dual_map _ n₁ (fun a b ha hb => gf2dot_pad_right a b n₂ (by rw [ha, hb]))
        B₁.X B₁.Z h₁.xrows h₁.zrows h₁.dual
    · exact Dual_map _ n₂ (fun a b _ _ => gf2dot_pad_left a b n₁)
        B₂.X B₂.Z h₂.xrows h₂.zrows h₂.dual
    · intro x hx d hd
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hd
      exact gf2dot_cross a r n₁ n₂ (h₁.xrows a ha)
    · intro b hb c hc
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact gf2dot_cross' r a n₁ n₂ (h₁.zrows a ha)

/-- **★★★ CODE COMPATIBILITY SURVIVES THE DIRECT SUM.**  Each padded check is orthogonal to the
opposite logicals of its own block (by the component `Compat`) and to the other block's (by
`gf2dot_cross`). -/
theorem Compat_directSum {c₁ c₂ : CSSCode} {B₁ B₂ : EncBasis} {k₁ k₂ : Nat}
    (hw₁ : B₁.Wf c₁.n k₁) (hw₂ : B₂.Wf c₂.n k₂)
    (h₁ : Compat c₁ B₁) (h₂ : Compat c₂ B₂) :
    Compat (c₁.directSum c₂) (EncBasis.directSum c₁.n c₂.n B₁ B₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with h | h <;> obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    · rw [List.length_append, h₁.hxlen s hs]; simp [zero_vec, CSSCode.directSum]
    · rw [List.length_append, h₂.hxlen s hs]; simp [zero_vec, CSSCode.directSum]
  · intro r hr
    rcases List.mem_append.mp hr with h | h <;> obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    · rw [List.length_append, h₁.hzlen s hs]; simp [zero_vec, CSSCode.directSum]
    · rw [List.length_append, h₂.hzlen s hs]; simp [zero_vec, CSSCode.directSum]
  · intro r hr z hz
    rcases List.mem_append.mp hr with hr' | hr' <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr' <;>
      rcases List.mem_append.mp hz with hz' | hz' <;> obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz'
    · rw [gf2dot_pad_right a b c₂.n (by rw [h₁.hxlen a ha, hw₁.zrows b hb])]
      exact h₁.xker a ha b hb
    · exact gf2dot_cross a b c₁.n c₂.n (h₁.hxlen a ha)
    · exact gf2dot_cross' a b c₁.n c₂.n (hw₁.zrows b hb)
    · rw [gf2dot_pad_left a b c₁.n]
      exact h₂.xker a ha b hb
  · intro r hr x hx
    rcases List.mem_append.mp hr with hr' | hr' <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr' <;>
      rcases List.mem_append.mp hx with hx' | hx' <;> obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx'
    · rw [gf2dot_pad_right a b c₂.n (by rw [h₁.hzlen a ha, hw₁.xrows b hb])]
      exact h₁.zker a ha b hb
    · exact gf2dot_cross a b c₁.n c₂.n (h₁.hzlen a ha)
    · exact gf2dot_cross' a b c₁.n c₂.n (hw₁.xrows b hb)
    · rw [gf2dot_pad_left a b c₁.n]
      exact h₂.zker a ha b hb

/-! ## §4. ★★ THE `m`-FOLD BLOCK SUM.

A register is `m` blocks.  Both constructions recurse the same way, so both preservation proofs
are one induction on `m`. -/

/-- `m` copies of a code, block-diagonally. -/
def CSSCode.replicateSum : Nat → CSSCode → CSSCode
  | 0,     _ => ⟨0, [], []⟩
  | m + 1, c => c.directSum (CSSCode.replicateSum m c)

/-- `m` copies of an encoding basis, padded to match. -/
def EncBasis.replicateSum : Nat → Nat → EncBasis → EncBasis
  | 0,     _, _ => ⟨[], []⟩
  | m + 1, n, B => EncBasis.directSum n (m * n) B (EncBasis.replicateSum m n B)

theorem CSSCode.replicateSum_n : ∀ (m : Nat) (c : CSSCode),
    (CSSCode.replicateSum m c).n = m * c.n
  | 0, c => by simp [CSSCode.replicateSum]
  | m + 1, c => by
      show c.n + (CSSCode.replicateSum m c).n = (m + 1) * c.n
      rw [CSSCode.replicateSum_n m c, Nat.succ_mul]
      omega

/-- **★★★ WELL-FORMEDNESS AT EVERY BLOCK COUNT** — one induction, no computation. -/
theorem EncBasis.replicateSum_wf {B : EncBasis} {n k : Nat} (hB : B.Wf n k) :
    ∀ m : Nat, (EncBasis.replicateSum m n B).Wf (m * n) (m * k)
  | 0 => ⟨by simp [EncBasis.replicateSum], by simp [EncBasis.replicateSum],
          by simp [EncBasis.replicateSum], by simp [EncBasis.replicateSum], trivial⟩
  | m + 1 => by
      have hrec := EncBasis.replicateSum_wf hB m
      have hd := EncBasis.directSum_wf hB hrec
      have hn : n + m * n = (m + 1) * n := by rw [Nat.succ_mul]; omega
      have hk : k + m * k = (m + 1) * k := by rw [Nat.succ_mul]; omega
      rw [hn, hk] at hd
      exact hd

/-- **★★★ COMPATIBILITY AT EVERY BLOCK COUNT.** -/
theorem Compat_replicateSum {c : CSSCode} {B : EncBasis} {k : Nat}
    (hB : B.Wf c.n k) (hc : Compat c B) :
    ∀ m : Nat, Compat (CSSCode.replicateSum m c) (EncBasis.replicateSum m c.n B)
  | 0 => ⟨by simp [CSSCode.replicateSum], by simp [CSSCode.replicateSum],
          by simp [CSSCode.replicateSum], by simp [CSSCode.replicateSum]⟩
  | m + 1 => by
      have hrecC := Compat_replicateSum hB hc m
      have hrecW : (EncBasis.replicateSum m c.n B).Wf (CSSCode.replicateSum m c).n (m * k) := by
        rw [CSSCode.replicateSum_n]
        exact EncBasis.replicateSum_wf hB m
      have hd := Compat_directSum hB hrecW hc hrecC
      have hn : (CSSCode.replicateSum m c).n = m * c.n := CSSCode.replicateSum_n m c
      rw [hn] at hd
      exact hd

/-! ## §5. ★★★ THE SHOR-SCALE INSTANCE — DERIVED, NOT CHECKED.

Seven `lp15` blocks carry the 21 logical qubits `VanillaShorLP15Encoding`'s layout allocates.
Nothing here evaluates a 105-qubit object: both facts are instances of §4. -/

/-- The `m`-block `lp15` memory. -/
def lpShorCode (m : Nat) : CSSCode := CSSCode.replicateSum m lp15

/-- Its encoding basis. -/
def lpShorBasis (m : Nat) : EncBasis := EncBasis.replicateSum m 15 Controls.B15

/-- **★★★ THE BASIS IS WELL-FORMED AND DUAL AT EVERY BLOCK COUNT.** -/
theorem lpShor_wf (m : Nat) : (lpShorBasis m).Wf (m * 15) (m * 3) :=
  EncBasis.replicateSum_wf Controls.B15_wf m

/-- **★★★ AND COMPATIBLE WITH THE COMPOSITE CODE, AT EVERY BLOCK COUNT.** -/
theorem lpShor_compat (m : Nat) : Compat (lpShorCode m) (lpShorBasis m) :=
  Compat_replicateSum Controls.B15_wf Controls.lp15_compat m

/-- The seven-block shape: `[[105, 21, ·]]`, the register `shorLayout` allocates. -/
theorem lpShor7_shape : (lpShorCode 7).n = 105 ∧ (lpShorBasis 7).X.length = 21 := by
  refine ⟨?_, ?_⟩
  · rw [lpShorCode, CSSCode.replicateSum_n]; rfl
  · exact (lpShor_wf 7).xlen

/-- **★ AND THE SQUARE FIRES AT THAT SCALE.**  The general theorem, instantiated at seven blocks
with nothing left to discharge — 21 logical qubits on 105 physical ones. -/
theorem shor_scale_square (log : StabilizerState) (P : PauliString)
    (hlog : ∀ g ∈ log, g.ops.length = 7 * 3) (hP : P.ops.length = 7 * 3) :
    (apply_PPM_pos (encState (lpShorCode 7) (lpShorBasis 7) log)
        (encPauli (lpShorCode 7).n (lpShorBasis 7) P)).map (·.ops)
      = (encState (lpShorCode 7) (lpShorBasis 7) (apply_PPM_pos log P)).map (·.ops) :=
  sim_square_ops (by rw [(lpShor7_shape).1]; exact lpShor_wf 7) (lpShor_compat 7) log P hlog hP

/-! ## §6. ★ NON-VACUITY.

The preservation theorems would be worthless if the composite were degenerate — zero width, zero
logicals, or a basis that collapsed under padding. -/

/-- **★ THE COMPOSITE IS NOT DEGENERATE**, and grows with the block count. -/
theorem composite_is_not_degenerate :
    (lpShorCode 1).n = 15 ∧ (lpShorCode 7).n = 105
    ∧ (lpShorBasis 1).X.length = 3 ∧ (lpShorBasis 7).X.length = 21
    ∧ (lpShorCode 0).n = 0 := by
  refine ⟨by rw [lpShorCode, CSSCode.replicateSum_n]; rfl, (lpShor7_shape).1,
          (lpShor_wf 1).xlen, (lpShor7_shape).2, rfl⟩

/-- **★★ PADDING DOES NOT COLLAPSE THE PAIRING.**  A two-block basis still separates the blocks:
block 0's `X̄₀` pairs to 1 with block 0's `Z̄₀` and to 0 with block 1's — which is the δ pattern
one level up, and the property `gf2dot_cross` exists to provide. -/
theorem two_block_pairing_separates :
    gf2dot ((lpShorBasis 2).X.getD 0 []) ((lpShorBasis 2).Z.getD 0 []) = true
    ∧ gf2dot ((lpShorBasis 2).X.getD 0 []) ((lpShorBasis 2).Z.getD 3 []) = false
    ∧ gf2dot ((lpShorBasis 2).X.getD 3 []) ((lpShorBasis 2).Z.getD 3 []) = true
    ∧ gf2dot ((lpShorBasis 2).X.getD 3 []) ((lpShorBasis 2).Z.getD 0 []) = false := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## §7. THE GATE. -/

#verify_clean gf2dot_append
#verify_clean gf2dot_pad_right
#verify_clean gf2dot_pad_left
#verify_clean gf2dot_cross
#verify_clean gf2dot_cross'
#verify_clean Dual_map
#verify_clean Dual_append
#verify_clean EncBasis.directSum_wf
#verify_clean Compat_directSum
#verify_clean CSSCode.replicateSum_n
#verify_clean EncBasis.replicateSum_wf
#verify_clean Compat_replicateSum
#verify_clean lpShor_wf
#verify_clean lpShor_compat
#verify_clean lpShor7_shape
#verify_clean shor_scale_square
#verify_clean composite_is_not_degenerate
#verify_clean two_block_pairing_separates

end FormalRV.QEC.Semantics.DS
