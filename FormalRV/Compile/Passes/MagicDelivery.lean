import FormalRV.Compile.Passes.Layout.LayoutSim

/-!
# Encoded deliveries commute with what acts off their wires (`prefetch-magic`)

The delivery half of the locality law the `prefetch-magic` pass needs (the Pauli half is
`Locality`). At the wire level, `prepW` on disjoint wire sets commute, and an operator that is the
identity on a preparation's wires commutes with it (built from WireView's `OffWire` facts). On
encoded states (the `Encoding` interface): a delivery commutes with logical and check operators
that act off the prepared blocks (`deliver_logical`, `deliver_check`), with another delivery on
disjoint blocks (`deliver_deliver`), with conjugation and frames (`deliver_conj`,
`magic_frame_comm`), intertwines A·V = V·A_L (`deliver_intertwined`), and commutes with the
projections and source branches of a measurement (`deliver_proj`, `deliver_sourceBranch`).
Standard axioms only. Not yet used: the program-level lemma (a delivery moved ahead of a call
is the same channel) is to be assembled from these. From formalrv-89's
`compiler/_scratch/magic-in-20261007/LocalDeliver.lean` (2026-10-07).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.WireView

open Matrix

variable {n : Nat}

/-- An operator that acts as the identity on every wire of `W` commutes with the insertion of a
state on `W`. -/
theorem insertOp_comm_of_offWire {k : Nat} {W : Fin k → Fin n} (ψ : Bits k → ℂ)
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : ∀ t, OffWire n (W t) A) :
    insertOp n W ψ * A = A * insertOp n W ψ := by
  simp only [insertOp, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  have : Commute (List.ofFn fun t ↦ wireOp n (W t) (ketBra (p t) 0)).prod A := by
    apply Commute.list_prod_left
    intro x hx
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
    exact hA t _
  exact this.eq

/-- Resets of two lists of wires commute. -/
theorem resets_comm : ∀ (l l' : List (Fin n)) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
    resets n l (resets n l' ρ) = resets n l' (resets n l ρ)
  | [], _, _ => rfl
  | v :: l, l', ρ => by
      show reset0 n v (resets n l (resets n l' ρ)) = resets n l' (reset0 n v (resets n l ρ))
      rw [resets_comm l l' ρ, reset0_resets_comm v l' (resets n l ρ)]

/-- **Preparations on disjoint wire sets commute.** -/
theorem prepW_comm {k k' : Nat} {W : Fin k → Fin n} {W' : Fin k' → Fin n}
    (hd : ∀ t t', W t ≠ W' t') (ψ : Bits k → ℂ) (ψ' : Bits k' → ℂ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    prepW n W ψ (prepW n W' ψ' ρ) = prepW n W' ψ' (prepW n W ψ ρ) := by
  -- each insertion is off every wire of the other set
  have hI' : ∀ t, OffWire n (W t) (insertOp n W' ψ') := fun t ↦
    offWire_insertOp (fun t' ↦ fun h ↦ hd t t' h.symm) ψ'
  have hI : ∀ t', OffWire n (W' t') (insertOp n W ψ) := fun t' ↦
    offWire_insertOp (fun t ↦ hd t t') ψ
  have hcomm : insertOp n W ψ * insertOp n W' ψ' = insertOp n W' ψ' * insertOp n W ψ :=
    insertOp_comm_of_offWire ψ hI'
  have hcommH : (insertOp n W' ψ')ᴴ * (insertOp n W ψ)ᴴ = (insertOp n W ψ)ᴴ * (insertOp n W' ψ')ᴴ := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hcomm]
  have hres : ∀ σ, resets n (List.ofFn W) (insertOp n W' ψ' * σ * (insertOp n W' ψ')ᴴ) =
      insertOp n W' ψ' * resets n (List.ofFn W) σ * (insertOp n W' ψ')ᴴ := fun σ ↦
    resets_conj _ (fun w hw ↦ by obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hw; exact hI' t)
      (fun w hw ↦ by obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hw; exact (hI' t).conjTranspose) σ
  have hres' : ∀ σ, resets n (List.ofFn W') (insertOp n W ψ * σ * (insertOp n W ψ)ᴴ) =
      insertOp n W ψ * resets n (List.ofFn W') σ * (insertOp n W ψ)ᴴ := fun σ ↦
    resets_conj _ (fun w hw ↦ by obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hw; exact hI t)
      (fun w hw ↦ by obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hw; exact (hI t).conjTranspose) σ
  simp only [prepW]
  rw [hres, hres', resets_comm (List.ofFn W) (List.ofFn W') ρ]
  calc insertOp n W ψ * (insertOp n W' ψ' * resets n (List.ofFn W') (resets n (List.ofFn W) ρ) *
          (insertOp n W' ψ')ᴴ) * (insertOp n W ψ)ᴴ
      = (insertOp n W ψ * insertOp n W' ψ') * resets n (List.ofFn W') (resets n (List.ofFn W) ρ) *
          ((insertOp n W' ψ')ᴴ * (insertOp n W ψ)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (insertOp n W' ψ' * insertOp n W ψ) * resets n (List.ofFn W') (resets n (List.ofFn W) ρ) *
          ((insertOp n W ψ)ᴴ * (insertOp n W' ψ')ᴴ) := by rw [hcomm, hcommH]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- An operator off every prepared wire passes a preparation from the left. -/
theorem prepW_mul_left {k : Nat} {W : Fin k → Fin n} (ψ : Bits k → ℂ)
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : ∀ t, OffWire n (W t) A)
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    prepW n W ψ (A * X) = A * prepW n W ψ X := by
  have hres : resets n (List.ofFn W) (A * X * 1) = A * resets n (List.ofFn W) X * 1 :=
    resets_conj _ (fun w hw ↦ by obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hw; exact hA t)
      (fun w _ ↦ OffWire.one) X
  simp only [Matrix.mul_one] at hres
  simp only [prepW, hres]
  rw [← Matrix.mul_assoc, insertOp_comm_of_offWire ψ hA]
  simp only [Matrix.mul_assoc]

/-- An operator off every prepared wire passes a preparation from the right. -/
theorem prepW_mul_right {k : Nat} {W : Fin k → Fin n} (ψ : Bits k → ℂ)
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : ∀ t, OffWire n (W t) A)
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    prepW n W ψ (X * A) = prepW n W ψ X * A := by
  have hres : resets n (List.ofFn W) (1 * X * A) = 1 * resets n (List.ofFn W) X * A :=
    resets_conj _ (fun w _ ↦ OffWire.one)
      (fun w hw ↦ by obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hw; exact hA t) X
  simp only [Matrix.one_mul] at hres
  have hc : (insertOp n W ψ)ᴴ * A = A * (insertOp n W ψ)ᴴ := by
    have h := insertOp_comm_of_offWire ψ (fun t ↦ (hA t).conjTranspose)
    have h2 := congrArg Matrix.conjTranspose h
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
    exact h2.symm
  simp only [prepW, hres]
  simp only [Matrix.mul_assoc, hc]

end FormalRV.Compile.Passes.WireView

/-! ## A delivery passes a logical product of other blocks, on encoded states -/

namespace FormalRV.Compile.Passes.Layout

open Matrix
open FormalRV.QParamQEC.Syntax
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.EncodingIsometry (encodeDensity)
open FormalRV.Compile.Passes.WireView (prepW bits OffWire offWire_product prepW_mul_left prepW_mul_right)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

/-- Every word of a successful grounding is on a wire of the logical register. -/
theorem groundWords_lt {dc lw k : Nat} :
    ∀ {t : List GroundFactor} {words : List Word}, groundWords dc lw k t = some words →
      ∀ u ∈ words, u.2 < lw
  | [], words, h => by simp [groundWords] at h; subst h; simp
  | f :: t, words, h => by
      simp only [groundWords, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨w, hw, ws, hws, rfl⟩ := h
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · unfold groundWord at hw
        by_cases hF : f.1 = "LogicalAncilla"
        · simp only [hF, if_true] at hw
          split_ifs at hw with h
          cases hw; exact h
        · simp only [hF, if_false] at hw
          split_ifs at hw with h
          cases hw; exact h.1
      · exact groundWords_lt (t := t) hws u hu

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}

/-- **A delivery passes a logical product of other blocks**, on the left and on the right, on
every encoded state: the product's logical words are off the prepared wires, and it intertwines
the encoding (`Encoding.logical`).  The product's Hermiticity is the model law. -/
theorem Encoding.deliver_logical (E : Encoding M fam dc lw k)
    {sp : FormalRV.QParamPPM.MagicSpecies} {b : Nat}
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (deliveryOf sp) ("LogicalAncilla", b, b + arity sp) = some ch)
    {t : List GroundFactor} {words : List Word} {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hfam : ∀ f ∈ t, f.1 = fam ∨ f.1 = "LogicalAncilla")
    (hw : groundWords dc lw k t = some words) (hP : M.logical t = some P) (hPh : Pᴴ = P)
    (hoff : ∀ u ∈ words, ∀ s : Fin (arity sp), u.2 ≠ ancWire dc k (b + s) 0)
    (R : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ) :
    ch (P * encodeDensity E.V R) = P * ch (encodeDensity E.V R) ∧
    ch (encodeDensity E.V R * P) = ch (encodeDensity E.V R) * P := by
  obtain ⟨hb, -, hch'⟩ := E.deliver sp b ch hch
  obtain ⟨hPV, -⟩ := E.logical t words P hfam hw hP
  set L := product lw words
  have hlt := groundWords_lt hw
  have hL : ∀ s : Fin (arity sp), OffWire lw ⟨ancWire dc k (b + s) 0, hb s⟩ L := fun s ↦
    offWire_product words fun u hu ↦ ⟨hlt u hu, fun h ↦ hoff u hu s (congrArg Fin.val h)⟩
  -- V† P = L† V†, from P V = V L and P Hermitian
  have hVP : E.Vᴴ * P = Lᴴ * E.Vᴴ := by
    have := congrArg Matrix.conjTranspose hPV
    simpa [Matrix.conjTranspose_mul, hPh] using this
  constructor
  · have h1 : P * encodeDensity E.V R = encodeDensity E.V (L * R) := by
      simp only [encodeDensity, ← Matrix.mul_assoc, hPV]
    rw [h1, hch', hch', prepW_mul_left _ hL]
    simp only [encodeDensity, ← Matrix.mul_assoc, hPV]
  · have h1 : encodeDensity E.V R * P = encodeDensity E.V (R * Lᴴ) := by
      simp only [encodeDensity, Matrix.mul_assoc, hVP]
    rw [h1, hch', hch', prepW_mul_right _ (fun s ↦ (hL s).conjTranspose)]
    simp only [encodeDensity, Matrix.mul_assoc, hVP]


/-- **A delivery passes a check that fixes the encoding** (a stabilizer of a block a represented
target addresses: `S * V = V`), on both sides, on every encoded state. -/
theorem Encoding.deliver_check (E : Encoding M fam dc lw k)
    {sp : FormalRV.QParamPPM.MagicSpecies} {b : Nat}
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (deliveryOf sp) ("LogicalAncilla", b, b + arity sp) = some ch)
    {S : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ} (hSV : S * E.V = E.V) (hSh : Sᴴ = S)
    (R : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ) :
    ch (S * encodeDensity E.V R) = S * ch (encodeDensity E.V R) ∧
    ch (encodeDensity E.V R * S) = ch (encodeDensity E.V R) * S := by
  obtain ⟨hb, -, hch'⟩ := E.deliver sp b ch hch
  have hVS : E.Vᴴ * S = E.Vᴴ := by
    have := congrArg Matrix.conjTranspose hSV
    simpa [Matrix.conjTranspose_mul, hSh] using this
  have hl : S * encodeDensity E.V R = encodeDensity E.V R := by
    simp only [encodeDensity, ← Matrix.mul_assoc, hSV]
  have hr : encodeDensity E.V R * S = encodeDensity E.V R := by
    simp only [encodeDensity, Matrix.mul_assoc, hVS]
  have hl' : ∀ X, S * encodeDensity E.V X = encodeDensity E.V X := fun X ↦ by
    simp only [encodeDensity, ← Matrix.mul_assoc, hSV]
  have hr' : ∀ X, encodeDensity E.V X * S = encodeDensity E.V X := fun X ↦ by
    simp only [encodeDensity, Matrix.mul_assoc, hVS]
  refine ⟨?_, ?_⟩
  · rw [hl, hch', hl']
  · rw [hr, hch', hr']

/-- **Deliveries on disjoint logical-ancilla ranges commute**, on every encoded state. -/
theorem Encoding.deliver_deliver (E : Encoding M fam dc lw k) (hk : 1 ≤ k)
    {sp sp' : FormalRV.QParamPPM.MagicSpecies} {b b' : Nat}
    {ch ch' : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (deliveryOf sp) ("LogicalAncilla", b, b + arity sp) = some ch)
    (hch2 : M.deliver (deliveryOf sp') ("LogicalAncilla", b', b' + arity sp') = some ch')
    (hd : b + arity sp ≤ b' ∨ b' + arity sp' ≤ b)
    (R : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ) :
    ch (ch' (encodeDensity E.V R)) = ch' (ch (encodeDensity E.V R)) := by
  obtain ⟨hb, -, h1⟩ := E.deliver sp b ch hch
  obtain ⟨hb', -, h2⟩ := E.deliver sp' b' ch' hch2
  rw [h2, h1, h1, h2, FormalRV.Compile.Passes.WireView.prepW_comm]
  intro t t' h
  have := congrArg Fin.val h
  simp only [ancWire] at this
  have ht := t.isLt
  have ht' := t'.isLt
  rcases hd with hd | hd
  · have : (b + t) * k < (b' + t') * k := Nat.mul_lt_mul_of_pos_right (by omega) hk
    omega
  · have : (b' + t') * k < (b + t) * k := Nat.mul_lt_mul_of_pos_right (by omega) hk
    omega


/-- A delivery commutes with conjugation by a logical product of other blocks (a frame), on every
encoded state. -/
theorem Encoding.deliver_conj (E : Encoding M fam dc lw k)
    {sp : FormalRV.QParamPPM.MagicSpecies} {b : Nat}
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (deliveryOf sp) ("LogicalAncilla", b, b + arity sp) = some ch)
    {t : List GroundFactor} {words : List Word} {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hfam : ∀ f ∈ t, f.1 = fam ∨ f.1 = "LogicalAncilla")
    (hw : groundWords dc lw k t = some words) (hP : M.logical t = some P) (hPh : Pᴴ = P)
    (hoff : ∀ u ∈ words, ∀ s : Fin (arity sp), u.2 ≠ ancWire dc k (b + s) 0)
    (R : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ) :
    ch (P * encodeDensity E.V R * Pᴴ) = P * ch (encodeDensity E.V R) * Pᴴ := by
  obtain ⟨hb, -, hch'⟩ := E.deliver sp b ch hch
  obtain ⟨hPV, -⟩ := E.logical t words P hfam hw hP
  set L := product lw words
  have hlt := groundWords_lt hw
  have hL : ∀ s : Fin (arity sp), OffWire lw ⟨ancWire dc k (b + s) 0, hb s⟩ L := fun s ↦
    offWire_product words fun u hu ↦ ⟨hlt u hu, fun h ↦ hoff u hu s (congrArg Fin.val h)⟩
  have hVP : E.Vᴴ * P = Lᴴ * E.Vᴴ := by
    have := congrArg Matrix.conjTranspose hPV
    simpa [Matrix.conjTranspose_mul, hPh] using this
  have h1 : P * encodeDensity E.V R * Pᴴ = encodeDensity E.V (L * R * Lᴴ) := by
    simp only [encodeDensity, hPh, ← Matrix.mul_assoc, hPV]
    simp only [Matrix.mul_assoc, hVP]
  rw [h1, hch', hch', prepW_mul_right _ (fun s ↦ (hL s).conjTranspose), prepW_mul_left _ hL]
  simp only [encodeDensity, hPh, ← Matrix.mul_assoc, hPV]
  simp only [Matrix.mul_assoc, hVP]

/-- **A `magic` statement commutes with a frame on other blocks, at the statement level**: from a
state with the helper at |0⟩ and an encoded block state, delivering then conjugating by `P ⊗ 1`
gives what conjugating then delivering gives (QecSemantics' `magic` step:
`channel (discardAncilla q) ⊗ₖ zeroState`; its `frame` step: `conj P`). -/
theorem Encoding.magic_frame_comm (E : Encoding M fam dc lw k)
    {sp : FormalRV.QParamPPM.MagicSpecies} {b : Nat}
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (deliveryOf sp) ("LogicalAncilla", b, b + arity sp) = some ch)
    {t : List GroundFactor} {words : List Word} {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hfam : ∀ f ∈ t, f.1 = fam ∨ f.1 = "LogicalAncilla")
    (hw : groundWords dc lw k t = some words) (hP : M.logical t = some P) (hPh : Pᴴ = P)
    (hoff : ∀ u ∈ words, ∀ s : Fin (arity sp), u.2 ≠ ancWire dc k (b + s) 0)
    (R : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ) :
    ch (FormalRV.QEC.Semantics.CanonicalSurgery.discardAncilla
        ((P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (encodeDensity E.V R ⊗ₖ zeroState) *
          (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ)) ⊗ₖ zeroState =
      (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (ch (FormalRV.QEC.Semantics.CanonicalSurgery.discardAncilla
          (encodeDensity E.V R ⊗ₖ zeroState)) ⊗ₖ zeroState) *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    FormalRV.QEC.Semantics.CanonicalSurgery.discardAncilla_tensor,
    FormalRV.QEC.Semantics.CanonicalSurgery.discardAncilla_tensor, zeroState_trace, one_smul,
    one_smul, E.deliver_conj hch hfam hw hP hPh hoff R, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]


/-- **A delivery commutes with conjugation by any operator that intertwines the encoding with an
operator off the prepared wires** (`A * V = V * A_L`), on every encoded state.  Frames (A a logical
product) and measurement projectors (A = projHalf P b) are instances. -/
theorem Encoding.deliver_intertwined (E : Encoding M fam dc lw k)
    {sp : FormalRV.QParamPPM.MagicSpecies} {b : Nat}
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (deliveryOf sp) ("LogicalAncilla", b, b + arity sp) = some ch)
    {A : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ} {AL : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ}
    (hAV : A * E.V = E.V * AL)
    (hAL : ∀ (s : Fin (arity sp)) (h : ancWire dc k (b + s) 0 < lw), OffWire lw ⟨ancWire dc k (b + s) 0, h⟩ AL)
    (R : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ) :
    ch (A * encodeDensity E.V R * Aᴴ) = A * ch (encodeDensity E.V R) * Aᴴ := by
  obtain ⟨hb, -, hch'⟩ := E.deliver sp b ch hch
  have hVA : E.Vᴴ * Aᴴ = ALᴴ * E.Vᴴ := by
    have := congrArg Matrix.conjTranspose hAV
    simpa [Matrix.conjTranspose_mul] using this
  have h1 : A * encodeDensity E.V R * Aᴴ = encodeDensity E.V (AL * R * ALᴴ) := by
    simp only [encodeDensity, ← Matrix.mul_assoc, hAV]
    simp only [Matrix.mul_assoc, hVA]
  rw [h1, hch', hch', prepW_mul_right _ (fun s ↦ (hAL s (hb s)).conjTranspose),
    prepW_mul_left _ (fun s ↦ hAL s (hb s))]
  simp only [encodeDensity, ← Matrix.mul_assoc, hAV]
  simp only [Matrix.mul_assoc, hVA]

/-- A logical measurement's projector of other blocks commutes with a delivery (the `measure`
statement's branch `projHalf P b * ρ * projHalf P b`), on every encoded state. -/
theorem Encoding.deliver_proj (E : Encoding M fam dc lw k)
    {sp : FormalRV.QParamPPM.MagicSpecies} {b : Nat}
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (deliveryOf sp) ("LogicalAncilla", b, b + arity sp) = some ch)
    {t : List GroundFactor} {words : List Word} {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hfam : ∀ f ∈ t, f.1 = fam ∨ f.1 = "LogicalAncilla")
    (hw : groundWords dc lw k t = some words) (hP : M.logical t = some P)
    (hoff : ∀ u ∈ words, ∀ s : Fin (arity sp), u.2 ≠ ancWire dc k (b + s) 0)
    (o : Bool) (R : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ) :
    ch (FormalRV.PauliRotation.projHalf P o * encodeDensity E.V R * (FormalRV.PauliRotation.projHalf P o)ᴴ) =
      FormalRV.PauliRotation.projHalf P o * ch (encodeDensity E.V R) * (FormalRV.PauliRotation.projHalf P o)ᴴ := by
  obtain ⟨hPV, -⟩ := E.logical t words P hfam hw hP
  have hlt := groundWords_lt hw
  refine E.deliver_intertwined hch (AL := FormalRV.PauliRotation.projHalf (product lw words) o) ?_ ?_ R
  · simp only [FormalRV.PauliRotation.projHalf, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hPV]
  · intro s h
    have hL : OffWire lw ⟨ancWire dc k (b + s) 0, h⟩ (product lw words) :=
      offWire_product words fun u hu ↦ ⟨hlt u hu, fun e ↦ hoff u hu s (congrArg Fin.val e)⟩
    exact OffWire.smul _ (OffWire.add OffWire.one (OffWire.smul _ hL))


/-- **A delivery commutes with a whole surgery block's branch** (`surgeryBlock_measures`: branch `o`
holds `sourceBranch P ρ o`) for a Hermitian logical product of other blocks, on every encoded
state. -/
theorem Encoding.deliver_sourceBranch (E : Encoding M fam dc lw k)
    {sp : FormalRV.QParamPPM.MagicSpecies} {b : Nat}
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (deliveryOf sp) ("LogicalAncilla", b, b + arity sp) = some ch)
    {t : List GroundFactor} {words : List Word} {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hfam : ∀ f ∈ t, f.1 = fam ∨ f.1 = "LogicalAncilla")
    (hw : groundWords dc lw k t = some words) (hP : M.logical t = some P) (hPh : Pᴴ = P)
    (hoff : ∀ u ∈ words, ∀ s : Fin (arity sp), u.2 ≠ ancWire dc k (b + s) 0)
    (o : Bool) (R : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ) :
    ch (FormalRV.QEC.Semantics.CanonicalSurgery.sourceBranch P (encodeDensity E.V R) o) =
      FormalRV.QEC.Semantics.CanonicalSurgery.sourceBranch P (ch (encodeDensity E.V R)) o := by
  have hPiH : (FormalRV.PauliRotation.projHalf P o)ᴴ = FormalRV.PauliRotation.projHalf P o := by
    cases o <;> simp [FormalRV.PauliRotation.projHalf, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_neg, hPh]
  have := E.deliver_proj hch hfam hw hP hoff o R
  rw [hPiH] at this
  simpa [FormalRV.QEC.Semantics.CanonicalSurgery.sourceBranch] using this

end FormalRV.Compile.Passes.Layout
