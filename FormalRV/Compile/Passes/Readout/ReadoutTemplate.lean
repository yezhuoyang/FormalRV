import FormalRV.QEC.Semantics.PPMInstrument

/-!
# The destructive readout template

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.10.

A transversal readout of a uniform positive representative `P̄ = σ₁ ⋯ σ_w` measures each factor
`σᵢ` of its support.  `readoutBranches σs b` lists the per-qubit projectors
`Π_s = ∏ᵢ projHalf σᵢ sᵢ` of the outcome strings `s` of parity `b`, one per string.

* `sum_readoutBranches`: they sum to the logical projector, `Σ_{par s = b} Π_s = Π̄_b`, where
  `Π̄_b = projHalf P̄ b`.  No law is needed.
* `readout_observes`: let the factors be commuting involutions, and let `A` commute with each
  factor; every operator on the other blocks does.  Grouping the strings by parity then gives
  the projective measurement of `P̄`:
  `Σ_{par s = b} tr(A Π_s ρ Π_s) = tr(A Π̄_b ρ Π̄_b)`.

The ideal semantics' `measLogical` (`QecSemantics.stmt`) is that projective measurement.  It
writes its band canonically, with parity `b`, the parity of every string of the branch.  What
the logical model cannot represent is the destroyed block, which is why `Lays.readout` masks the
port.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.ReadoutTemplate

open Matrix
open FormalRV.PauliRotation (projHalf)
open FormalRV.QEC.Semantics.Instr (projHalf_norm projHalf_idem comm_projHalf prod_comm sgn
  sgn_false sgn_true)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The per-qubit projectors of the outcome strings of parity `b`, one per string. -/
noncomputable def readoutBranches : List (Matrix d d ℂ) → Bool → List (Matrix d d ℂ)
  | [], b => if b then [] else [1]
  | σ :: rest, b =>
      (readoutBranches rest b).map (projHalf σ false * ·) ++
        (readoutBranches rest (!b)).map (projHalf σ true * ·)

/-- Two branch projectors, grouped by the parity of their outcomes, are the projector of the
product. -/
theorem projHalf_mul_split (P Q : Matrix d d ℂ) (b : Bool) :
    projHalf P false * projHalf Q b + projHalf P true * projHalf Q (!b) = projHalf (P * Q) b := by
  cases b <;>
    simp only [projHalf_norm, sgn_false, sgn_true, Bool.not_false, Bool.not_true, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add,
      smul_smul] <;>
    module

theorem sum_map_mul_left (X : Matrix d d ℂ) :
    ∀ L : List (Matrix d d ℂ), (L.map (X * ·)).sum = X * L.sum
  | [] => by simp
  | Y :: L => by simp [sum_map_mul_left X L, Matrix.mul_add]

/-- **The strings of parity `b` sum to the logical projector.** -/
theorem sum_readoutBranches :
    ∀ (σs : List (Matrix d d ℂ)) (b : Bool), (readoutBranches σs b).sum = projHalf σs.prod b
  | [], b => by
      cases b <;>
        simp only [readoutBranches, Bool.false_eq_true, ite_false, ite_true, List.sum_cons,
          List.sum_nil, add_zero, List.prod_nil, projHalf_norm, sgn_false, sgn_true] <;>
        module
  | σ :: rest, b => by
      simp only [readoutBranches, List.sum_append, sum_map_mul_left, sum_readoutBranches rest,
        List.prod_cons]
      exact projHalf_mul_split σ rest.prod b

/-- The factors of a representative: commuting involutions. -/
structure Factors (σs : List (Matrix d d ℂ)) : Prop where
  invol : ∀ σ ∈ σs, σ * σ = 1
  comm : σs.Pairwise (fun a b ↦ a * b = b * a)

theorem Factors.tail {σ : Matrix d d ℂ} {rest : List (Matrix d d ℂ)} (h : Factors (σ :: rest)) :
    Factors rest :=
  ⟨fun x hx ↦ h.invol x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp h.comm).2⟩

theorem Factors.head_comm {σ : Matrix d d ℂ} {rest : List (Matrix d d ℂ)}
    (h : Factors (σ :: rest)) : ∀ τ ∈ rest, σ * τ = τ * σ :=
  (List.pairwise_cons.mp h.comm).1

/-- The product of commuting involutions is an involution. -/
theorem prod_invol : ∀ (σs : List (Matrix d d ℂ)), Factors σs → σs.prod * σs.prod = 1
  | [], _ => by simp
  | σ :: rest, h => by
      have hR := prod_invol rest h.tail
      have hc : σ * rest.prod = rest.prod * σ := prod_comm rest h.head_comm
      rw [List.prod_cons, Matrix.mul_assoc, ← Matrix.mul_assoc rest.prod, ← hc, Matrix.mul_assoc,
        hR, Matrix.mul_one, h.invol σ (List.mem_cons_self)]

/-- Every branch projector is idempotent, and commutes with whatever commutes with every
factor. -/
theorem branch_laws : ∀ (σs : List (Matrix d d ℂ)), Factors σs → ∀ (b : Bool) (Pb : Matrix d d ℂ),
    Pb ∈ readoutBranches σs b →
      Pb * Pb = Pb ∧ ∀ τ : Matrix d d ℂ, (∀ σ ∈ σs, τ * σ = σ * τ) → τ * Pb = Pb * τ
  | [], _, b, Pb, hPb => by
      cases b <;> simp only [readoutBranches, Bool.false_eq_true, ite_false, ite_true,
        List.mem_singleton, List.not_mem_nil] at hPb
      subst hPb
      exact ⟨Matrix.one_mul 1, fun τ _ ↦ by rw [Matrix.mul_one, Matrix.one_mul]⟩
  | σ :: rest, h, b, Pb, hPb => by
      -- Pb = projHalf σ c * Pb' for a branch Pb' of the rest
      obtain ⟨c, Pb', hPb', rfl⟩ : ∃ c Pb', Pb' ∈ readoutBranches rest (if c then !b else b) ∧
          Pb = projHalf σ c * Pb' := by
        simp only [readoutBranches, List.mem_append, List.mem_map] at hPb
        rcases hPb with ⟨Pb', h', rfl⟩ | ⟨Pb', h', rfl⟩
        · exact ⟨false, Pb', by simpa using! h', rfl⟩
        · exact ⟨true, Pb', by simpa using! h', rfl⟩
      obtain ⟨hidem, hcomm⟩ := branch_laws rest h.tail _ Pb' hPb'
      -- the head's projector commutes with the rest's factors, hence with Pb'
      have hpc : projHalf σ c * Pb' = Pb' * projHalf σ c :=
        hcomm (projHalf σ c) (fun τ hτ ↦ (comm_projHalf (h.head_comm τ hτ).symm c).symm)
      refine ⟨?_, fun τ hτ ↦ ?_⟩
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pb', ← hpc, Matrix.mul_assoc, hidem,
          ← Matrix.mul_assoc, projHalf_idem (h.invol σ List.mem_cons_self)]
      · have h1 : τ * projHalf σ c = projHalf σ c * τ :=
          comm_projHalf (hτ σ List.mem_cons_self) c
        have h2 : τ * Pb' = Pb' * τ := hcomm τ (fun x hx ↦ hτ x (List.mem_cons_of_mem _ hx))
        rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]

omit [DecidableEq d] in
/-- For an idempotent `Pb` commuting with `A`, the conjugated branch reads as the one-sided one. -/
theorem trace_conj_idem {A Pb ρ : Matrix d d ℂ} (hidem : Pb * Pb = Pb) (hc : A * Pb = Pb * A) :
    trace (A * (Pb * ρ * Pb)) = trace (A * Pb * ρ) := by
  calc trace (A * (Pb * ρ * Pb)) = trace ((A * Pb * ρ) * Pb) := by simp only [Matrix.mul_assoc]
    _ = trace (Pb * (A * Pb * ρ)) := Matrix.trace_mul_comm _ _
    _ = trace (A * Pb * ρ) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc A, hidem]

theorem sum_trace_linear (A ρ : Matrix d d ℂ) :
    ∀ L : List (Matrix d d ℂ), (L.map fun Pb ↦ trace (A * Pb * ρ)).sum = trace (A * L.sum * ρ)
  | [] => by simp
  | Pb :: L => by
      simp only [List.map_cons, List.sum_cons, sum_trace_linear A ρ L, Matrix.mul_add,
        Matrix.add_mul, Matrix.trace_add]

/-- **The transversal readout is the projective logical measurement, on everything that commutes
with each factor.** -/
theorem readout_observes (σs : List (Matrix d d ℂ)) (h : Factors σs) (A ρ : Matrix d d ℂ)
    (hA : ∀ σ ∈ σs, A * σ = σ * A) (b : Bool) :
    ((readoutBranches σs b).map fun Pb ↦ trace (A * (Pb * ρ * Pb))).sum =
      trace (A * (projHalf σs.prod b * ρ * projHalf σs.prod b)) := by
  have hbr : ∀ Pb ∈ readoutBranches σs b, trace (A * (Pb * ρ * Pb)) = trace (A * Pb * ρ) :=
    fun Pb hPb ↦
      let ⟨hidem, hcomm⟩ := branch_laws σs h b Pb hPb
      trace_conj_idem hidem (hcomm A hA)
  rw [List.map_congr_left hbr, sum_trace_linear, sum_readoutBranches]
  exact (trace_conj_idem (projHalf_idem (prod_invol σs h) b)
    (comm_projHalf (prod_comm σs hA) b)).symm

end FormalRV.Compile.Passes.ReadoutTemplate
