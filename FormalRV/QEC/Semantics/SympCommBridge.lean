/-
  FormalRV.QEC.Semantics.SympCommBridge
  ─────────────────────────────────────
  **★★★★★★ THE BRIDGE: THE SYMPLECTIC FORM CONTROLS MATRIX COMMUTATION.**

  ## ⚠ THE OBLIGATION THIS DISCHARGES

  `PPMInstrument` proves the decode theorem for *commuting* observables, and its §6 shipped the
  remaining gap as a named `Prop` with no instance: at `lp15`'s width the merged generators are
  `2^15 × 2^15` matrices, so the commutation hypothesis could only be discharged by computation at
  width 1 and 2.  That is the last thing standing between the `GF(2)` checker and a statement about
  states.

  This module discharges it — **structurally, by induction on the Kronecker construction**, at
  arbitrary width.  Nothing here enumerates symplectic vectors; the only finite case analysis is the
  16-way single-qubit base case, which is where it belongs.

  ## ★ THE THEOREM

  ```
      opsMat n f * opsMat n g  =  (−1)^{anticParity n f g} • (opsMat n g * opsMat n f)
  ```

  `anticParity n f g` XORs the per-qubit anticommutation bits.  So two multi-qubit Paulis commute
  exactly when an even number of their qubits anticommute — the standard fact, now machine-checked
  ∀ n, ∀ f, ∀ g.

  §3 converts it to the `GF(2)` side: `antic (pauliOfBits x₁ z₁) (pauliOfBits x₂ z₂)` is literally
  `x₁z₂ ⊕ z₁x₂`, so `anticParity` IS the symplectic form `SympGadgetVerifier.sympBit`.

  ## ★★ WHAT THIS BUYS

  `prod_eigen`'s `hcomm` hypothesis is now discharged from a `GF(2)` computation the checker already
  performs (`mergedIsotropicOK`).  The chain
  ```
      isotropic (GF(2))  →  matrices commute  →  decode theorem  →  XOR reads the target
  ```
  is closed end to end, at arbitrary width.

  No `sorry`, no `axiom`, no `native_decide`, no enumeration of symplectic vectors.
-/
import FormalRV.QEC.Semantics.PPMInstrument
import FormalRV.PauliRotation.Semantics.Core
import FormalRV.QEC.Semantics.SympGadgetVerifier
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.SympBridge

open Matrix
open FormalRV.BQCode
open FormalRV.PauliRotation
open FormalRV.Framework.LDPC
open FormalRV.QEC.Semantics.Instr

/-! ## §1. ★★ THE SINGLE-QUBIT BASE CASE. -/

/-- Two single-qubit Paulis anticommute. -/
def antic (p q : Pauli) : Bool := ! Pauli.commutes p q

/-- **THE ANTICOMMUTING HALF.**  Its companion, `Pauli.toMatrix_comm_of_commutes`, already exists;
this is the case that was missing.  Sixteen single-qubit pairs — the honest base case of the
induction in §2, not an enumeration of anything that grows. -/
theorem toMatrix_anticomm (p q : Pauli) (h : Pauli.commutes p q = false) :
    Pauli.toMatrix p * Pauli.toMatrix q = -(Pauli.toMatrix q * Pauli.toMatrix p) := by
  cases p <;> cases q <;> (try simp [Pauli.commutes, Pauli.mul] at h) <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pauli.toMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply])

/-- **THE UNIFIED SINGLE-QUBIT LAW.**  `PQ = (−1)^{antic} QP`. -/
theorem toMatrix_sign (p q : Pauli) :
    Pauli.toMatrix p * Pauli.toMatrix q
      = sgn (antic p q) • (Pauli.toMatrix q * Pauli.toMatrix p) := by
  cases h : Pauli.commutes p q
  · rw [toMatrix_anticomm p q h]; simp [antic, h, sgn]
  · rw [Pauli.toMatrix_comm_of_commutes p q h]; simp [antic, h, sgn]

/-! ## §2. ★★★★★ THE MULTI-QUBIT LAW, BY INDUCTION ON THE KRONECKER RECURSION. -/

/-- The XOR of the per-qubit anticommutation bits.  Recursion mirrors `opsMat`'s exactly, which is
what makes the induction in `opsMat_comm_sign` go through with no length bookkeeping. -/
def anticParity : Nat → (Nat → Pauli) → (Nat → Pauli) → Bool
  | 0, _, _ => false
  | n + 1, f, g =>
      xor (antic (f 0) (g 0)) (anticParity n (fun i => f (i + 1)) (fun i => g (i + 1)))

/-- **★★★★★ THE COMMUTATION LAW AT ARBITRARY WIDTH.**  ∀ n, ∀ two Pauli assignments: the matrices
commute up to the sign given by the XOR of their per-qubit anticommutations.

The proof is one induction over the Kronecker recursion, using `Matrix.mul_kronecker_mul` and the
bilinearity of `⊗ₖ`.  No width is enumerated. -/
theorem opsMat_comm_sign (n : Nat) (f g : Nat → Pauli) :
    opsMat n f * opsMat n g = sgn (anticParity n f g) • (opsMat n g * opsMat n f) := by
  induction n generalizing f g with
  | zero => simp [opsMat, anticParity, sgn]
  | succ n ih =>
      have hR : opsMat (n + 1) g * opsMat (n + 1) f
          = Matrix.submatrix (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
              (opsMat n (fun i => g (i + 1)) * opsMat n (fun i => f (i + 1)))
              ((g 0).toMatrix * (f 0).toMatrix))
              (finProdFinEquiv.symm) (finProdFinEquiv.symm) := by
        show Matrix.reindex finProdFinEquiv finProdFinEquiv
              (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
                (opsMat n (fun i => g (i + 1))) (g 0).toMatrix)
            * Matrix.reindex finProdFinEquiv finProdFinEquiv
              (Matrix.kroneckerMap (· * ·)
                (opsMat n (fun i => f (i + 1))) (f 0).toMatrix) = _
        rw [Matrix.reindex_apply, Matrix.reindex_apply,
            Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _,
            ← Matrix.mul_kronecker_mul]
      show Matrix.reindex finProdFinEquiv finProdFinEquiv
            (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
              (opsMat n (fun i => f (i + 1))) (f 0).toMatrix)
          * Matrix.reindex finProdFinEquiv finProdFinEquiv
            (Matrix.kroneckerMap (· * ·)
              (opsMat n (fun i => g (i + 1))) (g 0).toMatrix) = _
      rw [Matrix.reindex_apply, Matrix.reindex_apply,
          Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _,
          ← Matrix.mul_kronecker_mul, ih, toMatrix_sign, hR,
          Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
      have hs : sgn (anticParity (n + 1) f g)
          = sgn (anticParity n (fun i => f (i + 1)) (fun i => g (i + 1)))
              * sgn (antic (f 0) (g 0)) := by
        show sgn (xor (antic (f 0) (g 0))
              (anticParity n (fun i => f (i + 1)) (fun i => g (i + 1)))) = _
        rw [sgn_xor]; ring
      rw [hs]
      rfl

/-- **★★★★★ THE BRIDGE.**  Even anticommutation parity ⟹ the matrices commute. -/
theorem opsMat_comm_of_parity (n : Nat) (f g : Nat → Pauli)
    (h : anticParity n f g = false) :
    opsMat n f * opsMat n g = opsMat n g * opsMat n f := by
  rw [opsMat_comm_sign n f g, h]
  simp [sgn]

/-- ...and odd parity gives genuine anticommutation, so the law is a dichotomy and not a
one-sided bound. -/
theorem opsMat_anticomm_of_parity (n : Nat) (f g : Nat → Pauli)
    (h : anticParity n f g = true) :
    opsMat n f * opsMat n g = -(opsMat n g * opsMat n f) := by
  rw [opsMat_comm_sign n f g, h]
  simp [sgn]

/-! ## §3. ★★★ THE `GF(2)` SIDE: `anticParity` IS THE SYMPLECTIC FORM. -/

/-- The Pauli named by an `(x, z)` bit pair. -/
def pauliOfBits (x z : Bool) : Pauli :=
  match x, z with
  | false, false => .I
  | true,  false => .X
  | false, true  => .Z
  | true,  true  => .Y

/-- **★★★ THE PER-QUBIT SYMPLECTIC IDENTITY.**  `antic = x₁z₂ ⊕ z₁x₂`, on the nose.  Proved by
case analysis on four `Bool`s — a split on a two-element type, not an enumeration. -/
theorem antic_pauliOfBits (x₁ z₁ x₂ z₂ : Bool) :
    antic (pauliOfBits x₁ z₁) (pauliOfBits x₂ z₂) = xor (x₁ && z₂) (z₁ && x₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> rfl

/-! ### The one-step law for `dotBit`.

`sympBit` is phrased with `dotBit`, a parity of a `countP`; `anticParity` is an XOR recursion.  A
single cons-law is the whole translation — an intermediate `xorFold` layer, which an earlier draft
carried, is redundant and has been removed. -/

/-- Adding one flips the parity bit. -/
theorem parity_succ (k : Nat) : decide ((k + 1) % 2 = 1) = ! decide (k % 2 = 1) := by
  have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h with h | h <;> simp [Nat.add_mod, h]

/-- **★★ THE CONS LAW.**  This is the only fact about `dotBit` the bridge needs. -/
theorem dotBit_cons (a b : Bool) (as bs : BoolVec) :
    dotBit (a :: as) (b :: bs) = xor (a && b) (dotBit as bs) := by
  show decide ((((a, b) :: (as.zip bs)).countP (fun p => p.1 && p.2)) % 2 = 1) = _
  rw [List.countP_cons]
  cases a <;> cases b <;> simp [parity_succ, dotBit]

/-- Pure Boolean rearrangement.  `xor` is associative and commutative, so this is AC-normalisation
— NOT a case split.  (An earlier draft proved it by sixteen `rfl`s; that was enumeration standing
in for algebra.) -/
theorem xor_rearrange (P Q U V : Bool) :
    xor (xor P Q) (xor U V) = xor (xor P U) (xor Q V) := by
  simp only [Bool.xor_assoc, Bool.xor_left_comm]

/-! ### §3b. ★★★★★ THE GLUE: `anticParity` IS `sympBit`. -/

/-- The Pauli assignment named by an `(x, z)` pair of bit-vectors. -/
def pauliFn (x z : BoolVec) : Nat → Pauli :=
  fun i => pauliOfBits (x.getD i false) (z.getD i false)

/-- Shifting the index is taking the tail — the step that makes the function-indexed recursion of
`anticParity` line up with the list recursion of `dotBit`. -/
theorem pauliFn_shift (a c : Bool) (as cs : BoolVec) :
    (fun i => pauliFn (a :: as) (c :: cs) (i + 1)) = pauliFn as cs := by
  funext i; rfl

/-- **★★★★★ THE GLUE LEMMA.**  The anticommutation parity of the Pauli assignments named by two
symplectic bit-vector pairs is exactly their symplectic form `x₁·z₂ ⊕ z₁·x₂`.

∀ width, ∀ four vectors of that width.  One induction; the arithmetic is `dotBit_cons` and the
Boolean algebra is `xor_rearrange`. -/
theorem anticParity_pauliFn : ∀ (n : Nat) (x₁ z₁ x₂ z₂ : BoolVec),
    x₁.length = n → z₁.length = n → x₂.length = n → z₂.length = n →
    anticParity n (pauliFn x₁ z₁) (pauliFn x₂ z₂) = xor (dotBit x₁ z₂) (dotBit z₁ x₂) := by
  intro n
  induction n with
  | zero =>
      intro x₁ z₁ x₂ z₂ h₁ h₂ h₃ h₄
      rw [List.length_eq_zero_iff.mp h₁, List.length_eq_zero_iff.mp h₂,
          List.length_eq_zero_iff.mp h₃, List.length_eq_zero_iff.mp h₄]
      rfl
  | succ n ih =>
      intro x₁ z₁ x₂ z₂ h₁ h₂ h₃ h₄
      cases x₁ with
      | nil => simp at h₁
      | cons a as =>
      cases z₁ with
      | nil => simp at h₂
      | cons c cs =>
      cases x₂ with
      | nil => simp at h₃
      | cons e es =>
      cases z₂ with
      | nil => simp at h₄
      | cons g gs =>
      show xor (antic (pauliOfBits a c) (pauliOfBits e g))
             (anticParity n (fun i => pauliFn (a :: as) (c :: cs) (i + 1))
                            (fun i => pauliFn (e :: es) (g :: gs) (i + 1))) = _
      rw [pauliFn_shift, pauliFn_shift, antic_pauliOfBits,
          ih as cs es gs (by simpa using h₁) (by simpa using h₂)
                         (by simpa using h₃) (by simpa using h₄),
          dotBit_cons, dotBit_cons]
      exact xor_rearrange _ _ _ _

/-- **★★★★★★ THE BRIDGE, END TO END.**  The checker's `sympBit` — a `GF(2)` computation on
`BoolVec`s — decides whether two `2^m × 2^m` complex matrices commute.

This is the statement `PPMInstrument` §6 named as an open obligation. -/
theorem opsMat_comm_of_sympBit (m : Nat) (p q : Symp.SPauli)
    (hp : p.length = 2 * m) (hq : q.length = 2 * m)
    (h : Symp.sympBit m p q = false) :
    opsMat m (pauliFn (Symp.xs m p) (Symp.zs m p))
      * opsMat m (pauliFn (Symp.xs m q) (Symp.zs m q))
    = opsMat m (pauliFn (Symp.xs m q) (Symp.zs m q))
      * opsMat m (pauliFn (Symp.xs m p) (Symp.zs m p)) := by
  refine opsMat_comm_of_parity m _ _ ?_
  have hxp : (Symp.xs m p).length = m := by
    show (p.take m).length = m
    rw [List.length_take, hp]; omega
  have hzp : (Symp.zs m p).length = m := by
    show (p.drop m).length = m
    rw [List.length_drop, hp]; omega
  have hxq : (Symp.xs m q).length = m := by
    show (q.take m).length = m
    rw [List.length_take, hq]; omega
  have hzq : (Symp.zs m q).length = m := by
    show (q.drop m).length = m
    rw [List.length_drop, hq]; omega
  rw [anticParity_pauliFn m _ _ _ _ hxp hzp hxq hzq]
  have : (dotBit (Symp.xs m p) (Symp.zs m q) != dotBit (Symp.zs m p) (Symp.xs m q)) = false := h
  cases hu : dotBit (Symp.xs m p) (Symp.zs m q) <;>
    cases hv : dotBit (Symp.zs m p) (Symp.xs m q) <;>
    rw [hu, hv] at this <;> simp_all

/-! ## §4. ★★★ DISCHARGING THE INSTRUMENT'S HYPOTHESIS AT ARBITRARY WIDTH. -/

/-- **★★★★★ THE COMPOSITION.**  A family of Pauli assignments that pairwise commute in the
`GF(2)` sense yields matrices satisfying BOTH hypotheses of `prod_eigen` — involution comes free
from `opsMat_mul_self`, commutation from §2.  So the decode theorem now applies at any width. -/
theorem decode_from_parity (n : Nat) (fs : List (Nat → Pauli)) (m : List Bool)
    (hlen : fs.length = m.length)
    (hpar : ∀ f ∈ fs, ∀ g ∈ fs, anticParity n f g = false) :
    (fs.map (opsMat n)).prod * bigProj (fs.map (opsMat n)) m
      = sgn (m.foldr xor false) • bigProj (fs.map (opsMat n)) m := by
  refine decode_reads_product _ m (by simpa using hlen) ?_ ?_
  · intro M hM
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hM
    exact opsMat_mul_self n f
  · intro M hM N hN
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hM
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hN
    exact opsMat_comm_of_parity n f g (hpar f hf g hg)

/-! ## §5. ★★ NON-VACUITY. -/

/-- `Z` on qubit 0, identity elsewhere. -/
def zAt (k : Nat) : Nat → Pauli := fun i => if i = k then .Z else .I
/-- `X` on qubit `k`. -/
def xAt (k : Nat) : Nat → Pauli := fun i => if i = k then .X else .I

/-- **★★ TWO `Z`s ON DIFFERENT QUBITS COMMUTE** — parity `false`, at width 3. -/
theorem zAt_zAt_parity : anticParity 3 (zAt 0) (zAt 1) = false := by decide

/-- **★★★ SO THEIR MATRICES COMMUTE**, via the bridge and not by computing `8 × 8` matrices. -/
theorem zAt_zAt_comm : opsMat 3 (zAt 0) * opsMat 3 (zAt 1) = opsMat 3 (zAt 1) * opsMat 3 (zAt 0) :=
  opsMat_comm_of_parity 3 (zAt 0) (zAt 1) zAt_zAt_parity

/-- **★★ `X` AND `Z` ON THE SAME QUBIT ANTICOMMUTE** — parity `true`, so the dichotomy is not
vacuously one-sided. -/
theorem xAt_zAt_parity : anticParity 3 (xAt 1) (zAt 1) = true := by decide

theorem xAt_zAt_anticomm :
    opsMat 3 (xAt 1) * opsMat 3 (zAt 1) = -(opsMat 3 (zAt 1) * opsMat 3 (xAt 1)) :=
  opsMat_anticomm_of_parity 3 (xAt 1) (zAt 1) xAt_zAt_parity

/-- **★★★ TWO ANTICOMMUTING PAIRS COMMUTE** — `X₀Z₁` against `Z₀X₁`: each qubit contributes an
anticommutation, and the two cancel.  This is the case a naive "disjoint support" test gets wrong,
and the parity gets right. -/
def xz01 : Nat → Pauli := fun i => if i = 0 then .X else if i = 1 then .Z else .I
def zx01 : Nat → Pauli := fun i => if i = 0 then .Z else if i = 1 then .X else .I

theorem xz01_zx01_parity : anticParity 3 xz01 zx01 = false := by decide

theorem xz01_zx01_comm : opsMat 3 xz01 * opsMat 3 zx01 = opsMat 3 zx01 * opsMat 3 xz01 :=
  opsMat_comm_of_parity 3 xz01 zx01 xz01_zx01_parity

/-- **★★★★★ THE DECODE THEOREM ON A GENUINELY PARALLEL FAMILY**, with the commutation hypothesis
discharged through the bridge rather than by matrix computation.  Two commuting observables at
width 3, outcomes `(1,0)`, so the XOR is `1` and their product reads `−1`. -/
theorem parallel_decode_width3 :
    ([zAt 0, zAt 1].map (opsMat 3)).prod * bigProj ([zAt 0, zAt 1].map (opsMat 3)) [true, false]
      = sgn (([true, false] : List Bool).foldr xor false)
          • bigProj ([zAt 0, zAt 1].map (opsMat 3)) [true, false] := by
  refine decode_from_parity 3 [zAt 0, zAt 1] [true, false] rfl ?_
  intro f hf g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hg
  rcases hf with h1 | h1 <;> rcases hg with h2 | h2 <;> subst h1 <;> subst h2
  · decide
  · exact zAt_zAt_parity
  · decide
  · decide

/-- **★★ AND THE `GF(2)` SIDE AGREES** on a concrete pair: the per-qubit identity is not vacuous. -/
theorem antic_matches_symplectic_bit :
    antic (pauliOfBits true false) (pauliOfBits false true) = true
    ∧ antic (pauliOfBits true false) (pauliOfBits true false) = false
    ∧ antic (pauliOfBits true true) (pauliOfBits false true) = true := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## §7. ★★★★★★ THE PIPELINE, SIMPLIFIED.

The point of the bridge is not to add an obligation but to REMOVE one.  `mergedIsotropicOK` is a
`GF(2)` `all`-check the verifier already performs; §7 shows it *is* pairwise commutation of the
corresponding operators, so the decode theorem's hypothesis costs nothing extra.

This is the elegance the pipeline should have: one clause, checked once, doing all the work. -/

/-- The operator a merged generator denotes. -/
noncomputable def rowMat (m : Nat) (r : Symp.SPauli) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  opsMat m (pauliFn (Symp.xs m r) (Symp.zs m r))

/-- **★★★★★★ ISOTROPY IS COMMUTATION.**  The verifier's `mergedIsotropicOK` clause, read as a
statement about `2^m × 2^m` complex matrices. -/
theorem isotropic_gives_commuting (m : Nat) (S : BoolMat)
    (hlen : ∀ r ∈ S, r.length = 2 * m) (h : Symp.isotropic m S = true) :
    ∀ p ∈ S, ∀ q ∈ S, rowMat m p * rowMat m q = rowMat m q * rowMat m p := by
  intro p hp q hq
  refine opsMat_comm_of_sympBit m p q (hlen p hp) (hlen q hq) ?_
  have h1 := (List.all_eq_true.mp h) p hp
  have h2 := (List.all_eq_true.mp h1) q hq
  simpa using h2

/-- **★★★★★★ THE DECODE THEOREM, FROM A CLAUSE THE CHECKER ALREADY RUNS.**

Given an isotropic generator set and any selection of it, XOR-ing the selected generators' outcomes
reads their product — ∀ width, ∀ selection, ∀ outcome string of matching length.  The involution
hypothesis is free (`opsMat_mul_self`), the commutation hypothesis is `mergedIsotropicOK`.

No extra clause, no width bound, no separate obligation. -/
theorem decode_from_isotropic (m : Nat) (S : BoolMat) (sel : List Symp.SPauli) (out : List Bool)
    (hlen : ∀ r ∈ S, r.length = 2 * m) (hiso : Symp.isotropic m S = true)
    (hsub : ∀ r ∈ sel, r ∈ S) (hout : sel.length = out.length) :
    (sel.map (rowMat m)).prod * bigProj (sel.map (rowMat m)) out
      = sgn (out.foldr xor false) • bigProj (sel.map (rowMat m)) out := by
  refine decode_reads_product _ out (by simpa using hout) ?_ ?_
  · intro M hM
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hM
    exact opsMat_mul_self m _
  · intro M hM N hN
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hM
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hN
    exact isotropic_gives_commuting m S hlen hiso r (hsub r hr) t (hsub t ht)

/-! ## §6. THE GATE. -/

#verify_clean toMatrix_anticomm
#verify_clean toMatrix_sign
#verify_clean opsMat_comm_sign
#verify_clean opsMat_comm_of_parity
#verify_clean opsMat_anticomm_of_parity
#verify_clean antic_pauliOfBits
#verify_clean parity_succ
#verify_clean dotBit_cons
#verify_clean xor_rearrange
#verify_clean pauliFn_shift
#verify_clean anticParity_pauliFn
#verify_clean opsMat_comm_of_sympBit
#verify_clean decode_from_parity
#verify_clean zAt_zAt_parity
#verify_clean zAt_zAt_comm
#verify_clean xAt_zAt_parity
#verify_clean xAt_zAt_anticomm
#verify_clean xz01_zx01_parity
#verify_clean xz01_zx01_comm
#verify_clean parallel_decode_width3
#verify_clean antic_matches_symplectic_bit
#verify_clean isotropic_gives_commuting
#verify_clean decode_from_isotropic

end FormalRV.QEC.Semantics.SympBridge
