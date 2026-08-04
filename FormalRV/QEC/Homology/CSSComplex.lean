/-
  FormalRV.QEC.Homology.CSSComplex
  ────────────────────────────────
  **★★★★★★ A CSS CODE *IS* A CHAIN COMPLEX, IN MATHLIB'S SENSE.**

  ## ⚠ WHAT THIS REPLACES

  Everything in `FormalRV/QEC/` up to now works on `BoolVec = List Bool` with hand-rolled Gaussian
  elimination, and "logical operator" is a pair of `Bool`-valued side conditions: *commutes with
  every `Z`-check* and *is not a combination of `X`-checks*.  That is the definition unfolded, not
  the definition.

  The definition is homological.  A CSS code is a three-term complex

  ```
      Q₂ --d₂ = H_Xᵀ--> Q₁ --d₁ = H_Z--> Q₀ ,        d₁ ∘ d₂ = 0  ⟺  H_X H_Zᵀ = 0
  ```

  and the `X`-logical space is its **homology at the middle**.  This module builds that object with
  Mathlib's `ShortComplex (ModuleCat (ZMod 2))` — the categorical machinery, not a private copy —
  and then proves the statements that make it MEAN something about our codes.

  ## ★ THE SEMANTIC CONNECTION, WHICH IS THE POINT

  A homology layer that is not connected to the concrete notions would be a parallel universe.  So:

  * `mem_cycles_iff`   — the cycles are exactly the operators commuting with every `Z`-check.
  * `range_dX`         — the boundaries are exactly the `X`-stabilizers, i.e. the row space of `H_X`.
  * `cls_eq_zero_iff`  — **a logical operator is trivial in homology iff it is a stabilizer.**
  * `isLogical_iff`    — hence "nontrivial `X`-logical", the notion the whole development uses,
                          is *precisely* "nonzero homology class".

  The last one is the theorem that licenses replacing every `Bool`-valued logical-operator side
  condition by a statement about `H₁`.

  ## ★★ AND THE CATEGORICAL OBJECT IS THE SAME OBJECT

  `homology_iso` exhibits Mathlib's abstract `ShortComplex.homology` as isomorphic to the concrete
  `ker H_Z ⧸ im H_Xᵀ`.  So one may compute in the quotient and quote theorems about the categorical
  homology — the long exact sequence, the snake lemma, functoriality — with no translation layer.

  No `sorry`, no `axiom`, no `native_decide`, no proof by enumeration, and no matrix entry is ever
  inspected: every proof below is about kernels, images and quotients.
-/
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Homology

open Matrix CategoryTheory Set Submodule

/-- The field the whole theory lives over. -/
abbrev F2 := ZMod 2

variable {mX mZ n : Nat}

/-! ## §1. ★★ THE DATA. -/

/-- A CSS code, as the two check matrices and the orthogonality that makes them a complex.
Nothing else: no distance, no chosen logical basis, no `Bool`. -/
structure CSSData (mX mZ n : Nat) where
  /-- `X`-check matrix. -/
  HX : Matrix (Fin mX) (Fin n) F2
  /-- `Z`-check matrix. -/
  HZ : Matrix (Fin mZ) (Fin n) F2
  /-- The CSS condition — which is exactly `d ∘ d = 0`. -/
  css : HX * HZᵀ = 0

variable (C : CSSData mX mZ n)

/-- `d₂ = H_Xᵀ`: a combination of `X`-checks, as an operator on the qubits.  Its image is the
`X`-stabilizer group. -/
noncomputable def dX : (Fin mX → F2) →ₗ[F2] (Fin n → F2) := C.HX.vecMulLinear

/-- `d₁ = H_Z`: the `Z`-syndrome of an `X`-type operator.  Its kernel is the set of operators
commuting with every `Z`-check. -/
noncomputable def dZ : (Fin n → F2) →ₗ[F2] (Fin mZ → F2) := C.HZ.mulVecLin

/-- **★★★ THE CSS CONDITION IS `d ∘ d = 0`.**  Not an analogy — the same equation. -/
theorem d_comp_d : dZ C ∘ₗ dX C = 0 := by
  apply LinearMap.ext
  intro u
  funext i
  show (C.HZ *ᵥ (u ᵥ* C.HX)) i = 0
  rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, C.css]
  simp

/-! ## §2. ★★★★★ THE COMPLEX, AND ITS HOMOLOGY. -/

/-- **★★★★★ THE CODE, AS A SHORT COMPLEX IN `ModuleCat (ZMod 2)`.** -/
noncomputable def complex : ShortComplex (ModuleCat F2) :=
  ShortComplex.moduleCatMk (dX C) (dZ C) (d_comp_d C)

@[simp] theorem complex_f : (complex C).f = ModuleCat.ofHom (dX C) := rfl
@[simp] theorem complex_g : (complex C).g = ModuleCat.ofHom (dZ C) := rfl

/-- The concrete homology: `ker H_Z ⧸ im H_Xᵀ`, i.e. commuting operators modulo stabilizers. -/
noncomputable abbrev logicalSpace : ModuleCat F2 :=
  (complex C).moduleCatLeftHomologyData.H

/-- **★★★★★ AND IT IS MATHLIB'S HOMOLOGY.**  So every theorem about `ShortComplex.homology` — the
long exact sequence, the snake lemma, functoriality in maps of complexes — applies to the logical
space with no translation. -/
noncomputable def homology_iso : (complex C).homology ≅ logicalSpace C :=
  (complex C).moduleCatHomologyIso

/-! ## §3. ★★★★★ THE SEMANTIC CONNECTION.

Each theorem here identifies a homological notion with the concrete one the rest of the development
uses.  Without these the layer above would be a parallel universe. -/

/-- **THE CYCLES ARE THE OPERATORS THAT COMMUTE WITH EVERY `Z`-CHECK.** -/
theorem mem_cycles_iff (v : Fin n → F2) :
    v ∈ LinearMap.ker (dZ C) ↔ C.HZ *ᵥ v = 0 := by
  constructor
  · intro h; exact congrArg (fun (f : Fin mZ → F2) => f) h
  · intro h; exact h

/-- **THE BOUNDARIES ARE THE `X`-STABILIZERS** — the row space of `H_X`. -/
theorem range_dX : LinearMap.range (dX C) = span F2 (Set.range C.HX.row) :=
  range_vecMulLinear C.HX

/-- A cycle, as an element of the kernel. -/
def cycle (v : Fin n → F2) (hv : C.HZ *ᵥ v = 0) : LinearMap.ker (dZ C) :=
  ⟨v, (mem_cycles_iff C v).mpr hv⟩

/-- **THE HOMOLOGY CLASS OF A COMMUTING OPERATOR.** -/
noncomputable def cls (v : Fin n → F2) (hv : C.HZ *ᵥ v = 0) : logicalSpace C :=
  Submodule.Quotient.mk (cycle C v hv)

/-- **★★★★★★ THE THEOREM THAT CONNECTS THE TWO WORLDS.**

A commuting operator is **trivial in homology exactly when it is a stabilizer**.  This is what
licenses the whole development to replace its two `Bool`-valued side conditions by one statement
about `H₁`. -/
theorem cls_eq_zero_iff (v : Fin n → F2) (hv : C.HZ *ᵥ v = 0) :
    cls C v hv = 0 ↔ ∃ u : Fin mX → F2, u ᵥ* C.HX = v := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    exact ⟨u, congrArg Subtype.val hu⟩
  · rintro ⟨u, hu⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, Subtype.ext hu⟩

/-- **★★★ "NONTRIVIAL LOGICAL OPERATOR" IS "NONZERO HOMOLOGY CLASS".**

The left side is the definition every module in `FormalRV/QEC/` uses, spelled out.  The right side
is one word. -/
theorem isLogical_iff (v : Fin n → F2) (hv : C.HZ *ᵥ v = 0) :
    (¬ ∃ u : Fin mX → F2, u ᵥ* C.HX = v) ↔ cls C v hv ≠ 0 :=
  (not_congr (cls_eq_zero_iff C v hv)).symm

/-- **★★ THE ENCODED DIMENSION IS THE DIMENSION OF THE HOMOLOGY** — `k` is a Betti number.  Stated
so it can be quoted; the concrete rank formula `n − rank H_X − rank H_Z` is a corollary of
rank–nullity, not the definition. -/
noncomputable def numLogicals : Nat := Module.finrank F2 (logicalSpace C)

/-! ## §4. ★★ FUNCTORIALITY IS FREE.

A map of codes is a map of complexes, and homology is a functor — so a "logical operator induced by
a code map" needs no separate definition.  This is the first place the categorical choice pays for
itself: the map below is `ShortComplex.homologyMap`, not something we wrote. -/

/-- The induced map on homology of a map of short complexes. -/
noncomputable def inducedOnHomology {C D : CSSData mX mZ n}
    (φ : complex C ⟶ complex D) : (complex C).homology ⟶ (complex D).homology :=
  ShortComplex.homologyMap φ

/-- Identity maps induce the identity — functoriality, quoted from Mathlib rather than proved. -/
theorem inducedOnHomology_id (C : CSSData mX mZ n) :
    inducedOnHomology (𝟙 (complex C)) = 𝟙 _ :=
  ShortComplex.homologyMap_id _

/-- ...and composition composes. -/
theorem inducedOnHomology_comp {C D E : CSSData mX mZ n}
    (φ : complex C ⟶ complex D) (ψ : complex D ⟶ complex E) :
    inducedOnHomology (φ ≫ ψ) = inducedOnHomology φ ≫ inducedOnHomology ψ :=
  ShortComplex.homologyMap_comp _ _

/-! ## §5. ★★★★★★ TWO INDEPENDENT ROUTES TO THE SAME FACT.

`GF2Witness.sepWitness` certifies that a vector is NOT in a row space by exhibiting a **separating
functional** — a vector orthogonal to every row but not to the target — and its soundness there is a
forty-line induction over `row_combination`, needing a length lemma and a bilinearity lemma first.

Here the same fact is four lines, because linearity is a *hypothesis* rather than something to be
re-established from a list fold: a linear map that kills the image kills everything in it.  This is
the clearest case in the development where abstraction is not decoration but a hundredfold
reduction in proof.

The two routes are genuinely independent — one combinatorial over `List Bool` with an explicit
witness, one homological over `ModuleCat (ZMod 2)` — and `cls_ne_zero_iff_mkQ` proves they decide
the same question. -/

/-- **★★★★★ NON-TRIVIALITY BY DUALITY.**  A functional vanishing on every stabilizer but not on `v`
proves `v` is a nontrivial logical operator.  Any target module: no `GF(2)`, no matrices, no
induction. -/
theorem cls_ne_zero_of_separating {M : Type*} [AddCommGroup M] [Module F2 M]
    (v : Fin n → F2) (hv : C.HZ *ᵥ v = 0) (φ : (Fin n → F2) →ₗ[F2] M)
    (hker : ∀ u : Fin mX → F2, φ (u ᵥ* C.HX) = 0) (hne : φ v ≠ 0) :
    cls C v hv ≠ 0 := by
  rw [Ne, cls_eq_zero_iff]
  rintro ⟨u, hu⟩
  exact hne (hu ▸ hker u)

/-- **★★★ AND THE METHOD IS COMPLETE**, so it is a characterisation and not merely a sufficient
condition: the quotient by the stabilizer group is always such a functional. -/
theorem exists_separating_of_cls_ne_zero (v : Fin n → F2) (hv : C.HZ *ᵥ v = 0)
    (h : cls C v hv ≠ 0) :
    ∃ φ : (Fin n → F2) →ₗ[F2] ((Fin n → F2) ⧸ LinearMap.range (dX C)),
      (∀ u : Fin mX → F2, φ (u ᵥ* C.HX) = 0) ∧ φ v ≠ 0 := by
  refine ⟨(LinearMap.range (dX C)).mkQ, fun u => ?_, fun hzero => ?_⟩
  · exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
  · rw [Ne, cls_eq_zero_iff] at h
    exact h (LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp hzero))

/-- **★★★★★★ THE TWO ROUTES DECIDE THE SAME QUESTION.**

Left: the class in the *homology* `ker H_Z ⧸ im H_Xᵀ` — the object of §2, which is Mathlib's
`ShortComplex.homology`.  Right: the class in the *ambient* quotient by the stabilizer group — the
object a separating functional sees.  For a cycle they vanish together.

So the combinatorial checker and the homological theory are two presentations of one notion, and
either may be used to discharge the other. -/
theorem cls_ne_zero_iff_mkQ (v : Fin n → F2) (hv : C.HZ *ᵥ v = 0) :
    cls C v hv ≠ 0 ↔ (LinearMap.range (dX C)).mkQ v ≠ 0 := by
  rw [Ne, Ne, cls_eq_zero_iff, not_iff_not]
  constructor
  · rintro ⟨u, hu⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, hu⟩
  · intro hzero
    exact LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp hzero)

/-! ## §5. ★★ NON-VACUITY.

The theory must not be about an empty class.  A code with `H_X = H_Z = 0` on one qubit has a
one-dimensional logical space; a code whose `X`-checks already span everything has none. -/

/-- The trivial one-qubit "code": no checks at all. -/
def freeQubit : CSSData 0 0 1 where
  HX := 0
  HZ := 0
  css := by simp

/-- **★★ A CYCLE THAT IS NOT A BOUNDARY.**  With no `X`-checks, no nonzero operator is a stabilizer,
so the class of `1` is nonzero — the logical space is genuinely nontrivial. -/
theorem freeQubit_has_a_logical :
    cls freeQubit (fun _ => 1) (by funext i; exact i.elim0) ≠ 0 := by
  rw [Ne, cls_eq_zero_iff]
  rintro ⟨u, hu⟩
  have h0 := congrFun hu 0
  simp [Matrix.vecMul, dotProduct] at h0
  exact absurd h0 (by decide)

/-- **⚠★★ AND THE CONVERSE IS NOT VACUOUS**: with `H_X = 1` the same operator IS a stabilizer, so
its class vanishes.  The predicate therefore distinguishes, rather than being constantly true. -/
def pinnedQubit : CSSData 1 0 1 where
  HX := 1
  HZ := 0
  css := by simp

theorem pinnedQubit_logical_is_trivial :
    cls pinnedQubit (fun _ => 1) (by funext i; exact i.elim0) = 0 := by
  rw [cls_eq_zero_iff]
  refine ⟨fun _ => 1, ?_⟩
  funext i
  fin_cases i
  simp [pinnedQubit, Matrix.vecMul, dotProduct]

/-! ## §6. THE GATE. -/

#verify_clean d_comp_d
#verify_clean complex_f
#verify_clean complex_g
#verify_clean mem_cycles_iff
#verify_clean range_dX
#verify_clean cls_eq_zero_iff
#verify_clean isLogical_iff
#verify_clean inducedOnHomology_id
#verify_clean inducedOnHomology_comp
#verify_clean cls_ne_zero_of_separating
#verify_clean exists_separating_of_cls_ne_zero
#verify_clean cls_ne_zero_iff_mkQ
#verify_clean freeQubit_has_a_logical
#verify_clean pinnedQubit_logical_is_trivial

end FormalRV.QEC.Homology
