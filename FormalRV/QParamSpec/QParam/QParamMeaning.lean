import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.Norm
import FormalRV.Core.UComUnitary
import FormalRV.QParamSpec.ExprLemmas

/-!
# Meaning of a parsed spec block on the canonical rail

This module says what it means for a program to satisfy a parsed spec block, on the rail `c_eval`.
It maps kets and assertions to states (`Ket.toVec`, `Assertion.toVec`), shows that a writer denotes
a projector (`Writer.proj`, `padBand`), and defines the obligations for the columns:
`satisfiesWriter` and `satisfiesKetStab` for `ensures`, with `forgetRest` for the wires an assertion
does not name, the Hoare triple `specTriple`, the cost check `specCostOK`, and the Born read-off
`specOutcomes` for `outcomes`. It also defines the classical-register check `specCregOf` and the
context `blockCtx` derived from a block and its elaboration environment.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open Matrix

/-! ## §1 A ket, as a state on the canonical rail -/

/-- The state of a ket. `Ket.denote` gives a formal superposition, `f_to_vec` turns each of its
basis assignments into a vector, and the sum is the state.

The ambient assignment is `fun _ => false`, so a wire that the ket does not name is `|0⟩`. -/
noncomputable def Ket.toVec (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (k : Ket) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ((Ket.denote de fuel c k (fun _ => false)).map
    (fun p => p.1 • f_to_vec dim p.2)).sum

/-- An `assumes`/`ensures` assertion, as a state. -/
noncomputable def Assertion.toVec (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (a : Assertion) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  Ket.toVec de fuel c dim a.ket

/-! ## §1a `toVec` of a basis writer

`Ket.toVec` sums over the list that `Ket.denote` returns. A writer whose leaves are all
computational-basis kets (`ketE`, `ketConst`, and `tensor`s of those) denotes a singleton
`[(1, g)]`, so its `toVec` is a single `f_to_vec`. Only `ketPlus` and `ketMinus` branch. -/

/-- Is every leaf of this writer a computational-basis ket? -/
def isBasisWriter : Writer → Bool
  | .ketE _ _     => true
  | .ketConst _ _ => true
  | .tensor l r   => isBasisWriter l && isBasisWriter r
  | .ketPlus _    => false
  | .ketMinus _   => false

/-- The assignment that a basis writer writes. It follows the basis arms of `Writer.denote`:
`tensor` threads left to right, the order in which `denote`'s `flatMap` composes. On `ketPlus` and
`ketMinus`, which are not basis writers, it returns its input. -/
noncomputable def basisOf (de : DefEnv) (fuel : Nat) (c : Ctx) : Writer → BasisFn → BasisFn
  | .ketE e b,     f => writeBits (b.wires de fuel c) (toN (SExpr.evalF de fuel c e)) f
  | .ketConst bit b, f => (b.wires de fuel c).foldl (fun g w => setAt g w bit) f
  | .tensor l r,   f => basisOf de fuel c r (basisOf de fuel c l f)
  | .ketPlus _,    f => f
  | .ketMinus _,   f => f

/-- **A basis writer denotes a singleton.**  Induction on the writer; `tensor` multiplies the
    two amplitudes, and `1 * 1 = 1`. -/
theorem denote_singleton_of_isBasis (de : DefEnv) (fuel : Nat) (c : Ctx) :
    ∀ (w : Writer), isBasisWriter w = true → ∀ f : BasisFn,
      Writer.denote de fuel c w f = [((1 : ℂ), basisOf de fuel c w f)] := by
  intro w
  induction w with
  | ketE e b     => intro _ f; rfl
  | ketConst b b'=> intro _ f; rfl
  | ketPlus b    => intro h _; simp [isBasisWriter] at h
  | ketMinus b   => intro h _; simp [isBasisWriter] at h
  | tensor l r ihl ihr =>
      intro h f
      simp only [isBasisWriter, Bool.and_eq_true] at h
      obtain ⟨hl, hr⟩ := h
      show (Writer.denote de fuel c l f).flatMap
             (fun p => (Writer.denote de fuel c r p.2).map (fun q => (p.1 * q.1, q.2))) = _
      rw [ihl hl f]
      simp [ihr hr (basisOf de fuel c l f), basisOf]

/-- **…so its `toVec` is a single `f_to_vec`.**  The scalar is `1`, so nothing is left to
    normalise — this is what turns a state obligation into a statement about a basis assignment,
    which the gate lemmas (`Gate.applyNat_CX`, `uc_eval_toUCom_acts_on_basis`) already speak. -/
theorem toVec_of_isBasis (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (w : Writer) (h : isBasisWriter w = true) :
    Ket.toVec de fuel c dim (.w w) = f_to_vec dim (basisOf de fuel c w (fun _ => false)) := by
  show ((Writer.denote de fuel c w (fun _ => false)).map
          (fun p => p.1 • f_to_vec dim p.2)).sum = _
  rw [denote_singleton_of_isBasis de fuel c w h (fun _ => false)]
  simp

/-- A list bind of `pure ∘ f` is `map f`. -/
theorem bindPure {α β : Type} (f : α → β) (l : List α) :
    (l >>= fun a => pure (f a)) = l.map f := List.map_eq_flatMap.symm

/-- **The `toVec` normal form of a `Σ k . α(k) · basisWriter`.** -/
theorem toVec_sumBasis (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (nm : String) (bd : SExpr) (anm : String) (ie : SExpr) (W : Writer)
    (hW : isBasisWriter W = true) (n : Nat) (hn : toN (SExpr.evalF de fuel c bd) = n) :
    Ket.toVec de fuel c dim (.sum nm bd (.smul (SExpr.amp anm ie) (.w W)))
      = ((List.range n).map (fun j =>
          (SExpr.evalF de fuel (c.withVar nm ((j : Nat) : ℂ)) (SExpr.amp anm ie) * 1)
            • f_to_vec dim
                (basisOf de fuel (c.withVar nm ((j : Nat) : ℂ)) W (fun _ => false)))).sum := by
  have hsing : ∀ (c' : Ctx) (f : BasisFn),
      Writer.denote de fuel c' W f = [((1 : ℂ), basisOf de fuel c' W f)] :=
    fun c' f => denote_singleton_of_isBasis de fuel c' W hW f
  have hd : Ket.denote de fuel c (.sum nm bd (.smul (SExpr.amp anm ie) (.w W))) (fun _ => false)
      = (List.range n).map (fun j =>
          (SExpr.evalF de fuel (c.withVar nm ((j : Nat) : ℂ)) (SExpr.amp anm ie) * 1,
           basisOf de fuel (c.withVar nm ((j : Nat) : ℂ)) W (fun _ => false))) := by
    simp only [Ket.denote, hsing, hn, List.map_cons, List.map_nil, ← List.map_eq_flatMap,
      bindPure, List.map_map, Function.comp_def]
  show ((Ket.denote de fuel c _ (fun _ => false)).map (fun p => p.1 • f_to_vec dim p.2)).sum = _
  rw [hd, List.map_map]
  rfl

/-- **A unitary cell on a pure state stays pure, and the vector is all that moves.**

`c_eval (Com.embedU U) ρ` is `U ρ Uᴴ`, so on `ρ = v vᴴ` the whole channel step collapses to `U v`.
That is what lets a gadget proof be about a basis assignment rather than about a density matrix:
combined with `toVec_of_isBasis`, a parsed `assumes` becomes `f_to_vec g`, this turns the channel
into `uc_eval U * f_to_vec g`, and the gate lemmas (`gate_cx_acts_on_basis` and its siblings) state
exactly that product.

Not specific to any gate — `U` is arbitrary, so every basis-writer gadget in the corpus crosses
this step with the same lemma instead of re-deriving the `ᴴ` bookkeeping. -/
theorem c_eval_embedU_pure {dim : Nat} (U : BaseUCom dim)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.embedU U) (v * vᴴ) = (uc_eval U * v) * (uc_eval U * v)ᴴ := by
  show uc_eval U * (v * vᴴ) * (uc_eval U)ᴴ = _
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ## §1b A writer denotes a projector

On the density rail a writer is a projector, and `⊗` on disjoint bands is the product of commuting
projectors. `{{ w }}` is then the statement `P * ρ * Pᴴ = ρ`, which is the form of the clauses of
`dj_A`. It constrains the band that the writer names and leaves the other wires free. A writer of
`k` bands is a product of `k` projectors, so it can be proved band by band.

A general `Ket`, such as `Σ v < e . α(v) * |v⟩`, is not covered here. Its meaning is
`satisfiesKetStab` in §1c′. -/

/-- The band construction: the matrix `M j` sits on the wire at position `j` of the band, and
`padBand` multiplies these into one operator.

`BaseUCom.proj q dim b` is `pad_u dim q (bool_to_matrix b)` by definition, and `pmProj` is a pad on
one wire too (`pmProj_eq_pad`). So one fold over `pad_u` covers the whole `Writer` grammar, and §1c
proves Hermiticity, idempotence and commutation across wires once for all of it. -/
noncomputable def padBand (dim : Nat) (ws : List Nat)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) : Square dim :=
  ws.zipIdx.foldl (fun P p => P * pad_u dim p.1 (M p.2)) 1

/-- The projector onto `|b⟩` across a band's wires. -/
noncomputable def bandProj (dim : Nat) (ws : List Nat) (bitAt : Nat → Bool) : Square dim :=
  ws.zipIdx.foldl (fun P p => P * BaseUCom.proj p.1 dim (bitAt p.2)) 1

/-- …and it is the one construction, definitionally — `proj` unfolds to `pad_u`. -/
theorem bandProj_eq_padBand (dim : Nat) (ws : List Nat) (bitAt : Nat → Bool) :
    bandProj dim ws bitAt = padBand dim ws (fun j => BaseUCom.bool_to_matrix (bitAt j)) := rfl

/-- `|+⟩` and `|−⟩` as projectors: `H · P_b · H`, with `b = false` for `|+⟩` and `b = true` for
`|−⟩`. The `minusProj` of Deutsch-Jozsa is the case `b = true`
(`FormalRV.Examples.DJ.Spec.minusProj_is_pmProj`, by `rfl`). -/
noncomputable def pmProj (dim q : Nat) (minus : Bool) : Square dim :=
  uc_eval (BaseUCom.H q : BaseUCom dim) * BaseUCom.proj q dim minus
    * uc_eval (BaseUCom.H q : BaseUCom dim)

/-- The 2×2 behind `|±⟩`: `H · P_b · H`.  `rotation (π/2) 0 π` is the tree's `H`, as
    `FormalRV/Examples/DJ/GadgetSpec.lean`'s `minusProj_eq_pad` uses it. -/
noncomputable def pmMat (minus : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotation (Real.pi / 2) 0 Real.pi * BaseUCom.bool_to_matrix minus
    * rotation (Real.pi / 2) 0 Real.pi

/-- `pmProj` is a single-wire pad — DJ's `minusProj_eq_pad`, generalised to both signs.  This is
    what lets `|±⟩` bands share `padBand`'s one toolbox with computational-basis bands. -/
theorem pmProj_eq_pad (dim q : Nat) (minus : Bool) :
    pmProj dim q minus = pad_u dim q (pmMat minus) := by
  show pad_u dim q _ * pad_u dim q _ * pad_u dim q _ = _
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
  rfl

/-! ### §1c The band toolbox — proved once, for every `Writer` flavour

Assembled from Mathlib and FormalRV; no matrix algebra is re-proved here:
    `Matrix.conjTranspose_list_prod`, `List.Perm.prod_eq'`, `Commute.list_prod_right`,
    `IsIdempotentElem.mul_of_commute`, and FormalRV's `pad_u_disjoint_comm'` / `pad_u_conjTranspose`
    / `pad_u_mul_pad_u`. -/

/-- A product of pairwise-commuting Hermitian factors is Hermitian. -/
theorem prod_conjTranspose {dim : Nat} (L : List (Square dim)) (hH : ∀ M ∈ L, Mᴴ = M)
    (hP : L.Pairwise Commute) : (L.prod)ᴴ = L.prod := by
  rw [Matrix.conjTranspose_list_prod]
  have hmap : L.map Matrix.conjTranspose = L := by
    rw [List.map_congr_left (g := id) (fun M hM => hH M hM)]; exact List.map_id L
  rw [hmap]
  exact (List.Perm.prod_eq' (List.reverse_perm L).symm hP).symm

/-- A product of pairwise-commuting idempotents is idempotent. -/
theorem prod_idem {dim : Nat} : ∀ (L : List (Square dim)), (∀ M ∈ L, IsIdempotentElem M) →
    L.Pairwise Commute → IsIdempotentElem L.prod
  | [], _, _ => by simpa using IsIdempotentElem.one
  | x :: t, hI, hP => by
      have hx : IsIdempotentElem x := hI x (by simp)
      have ht : IsIdempotentElem t.prod :=
        prod_idem t (fun M hM => hI M (by simp [hM])) (List.Pairwise.of_cons hP)
      have hc : Commute x t.prod :=
        Commute.list_prod_right t x (fun y hy => List.rel_of_pairwise_cons hP hy)
      simpa using IsIdempotentElem.mul_of_commute hc hx ht

/-- The factors of a `padBand`, in order. -/
noncomputable def padFactors (dim : Nat) (ws : List Nat)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) : List (Square dim) :=
  ws.zipIdx.map (fun p => pad_u dim p.1 (M p.2))

theorem padBand_eq_prod (dim : Nat) (ws : List Nat) (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) :
    padBand dim ws M = (padFactors dim ws M).prod := by
  have gen : ∀ (l : List (Nat × Nat)) (init : Square dim),
      l.foldl (fun P p => P * pad_u dim p.1 (M p.2)) init
        = init * (l.map (fun p => pad_u dim p.1 (M p.2))).prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih => intro init; simp [ih, Matrix.mul_assoc]
  simpa [padFactors] using! gen ws.zipIdx 1

/-- The factors of a band commute pairwise. `Nodup` puts them on distinct wires, which is what
`pad_u_disjoint_comm'` needs. -/
theorem padFactors_pairwise (dim : Nat) (ws : List Nat) (h : ws.Nodup)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) : (padFactors dim ws M).Pairwise Commute := by
  have hz : ws.zipIdx.Pairwise (fun p q => p.1 ≠ q.1) := by
    have hmap : ws.zipIdx.map Prod.fst = ws := by simp
    have hnd : (ws.zipIdx.map Prod.fst).Nodup := by rw [hmap]; exact h
    exact List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnd)
  exact List.Pairwise.map _ (fun p q hpq => pad_u_disjoint_comm' dim p.1 q.1 _ _ hpq) hz

/-- **A product of stabilisers stabilises.**  If every factor fixes `ρ` under conjugation, so
    does their product — the inner conjugations cancel one at a time.

A parsed writer denotes one projector (`⊗` is `*`), while a statement such as `dj_A` is a
conjunction of stabilisations, one per band. This lemma derives the first from the second. -/
theorem prod_stabilises {dim : Nat} (ρ : DensityMat dim) :
    ∀ (L : List (Square dim)), (∀ M ∈ L, M * ρ * Mᴴ = ρ) → L.prod * ρ * (L.prod)ᴴ = ρ
  | [], _ => by simp
  | x :: t, h => by
      have hx : x * ρ * xᴴ = ρ := h x (by simp)
      have ht : t.prod * ρ * (t.prod)ᴴ = ρ :=
        prod_stabilises ρ t (fun M hM => h M (by simp [hM]))
      calc (x :: t).prod * ρ * ((x :: t).prod)ᴴ
          = x * (t.prod * ρ * (t.prod)ᴴ) * xᴴ := by
            simp [List.prod_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = ρ := by rw [ht, hx]

/-- …so a band stabilises as soon as each of its cells does. -/
theorem padBand_stabilises (dim : Nat) (ws : List Nat) (M : Nat → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : DensityMat dim)
    (h : ∀ p ∈ ws.zipIdx, pad_u dim p.1 (M p.2) * ρ * (pad_u dim p.1 (M p.2))ᴴ = ρ) :
    padBand dim ws M * ρ * (padBand dim ws M)ᴴ = ρ := by
  rw [padBand_eq_prod]
  refine prod_stabilises ρ _ ?_
  intro P hP
  simp only [padFactors, List.mem_map] at hP
  obtain ⟨p, hp, rfl⟩ := hP
  exact h p hp

/-- **A band of Hermitian cells is Hermitian.**  One theorem, every `Writer` flavour. -/
theorem padBand_conjTranspose (dim : Nat) (ws : List Nat) (h : ws.Nodup)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ j, (M j)ᴴ = M j) :
    (padBand dim ws M)ᴴ = padBand dim ws M := by
  rw [padBand_eq_prod]
  refine prod_conjTranspose _ ?_ (padFactors_pairwise dim ws h M)
  intro P hP
  simp only [padFactors, List.mem_map] at hP
  obtain ⟨p, _, rfl⟩ := hP
  rw [pad_u_conjTranspose, hM]

/-- **A band of idempotent cells is idempotent.** -/
theorem padBand_idem (dim : Nat) (ws : List Nat) (h : ws.Nodup)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ j, M j * M j = M j) :
    padBand dim ws M * padBand dim ws M = padBand dim ws M := by
  rw [padBand_eq_prod]
  refine prod_idem _ ?_ (padFactors_pairwise dim ws h M)
  intro P hP
  simp only [padFactors, List.mem_map] at hP
  obtain ⟨p, _, rfl⟩ := hP
  show pad_u dim p.1 (M p.2) * pad_u dim p.1 (M p.2) = _
  rw [pad_u_mul_pad_u, hM]

/-- **`tr(P ρ Pᴴ) = tr(P ρ)`** — the two Born spellings coincide on any band. -/
theorem padBand_trace_sandwich (dim : Nat) (ws : List Nat) (h : ws.Nodup)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) (hH : ∀ j, (M j)ᴴ = M j) (hI : ∀ j, M j * M j = M j)
    (ρ : DensityMat dim) :
    Matrix.trace (padBand dim ws M * ρ * (padBand dim ws M)ᴴ)
      = Matrix.trace (padBand dim ws M * ρ) := by
  rw [padBand_conjTranspose dim ws h M hH, Matrix.trace_mul_cycle, padBand_idem dim ws h M hI]

-- `BaseUCom.bool_to_matrix_conjTranspose` is in `Core/UComUnitary.lean` §2b.

theorem bool_to_matrix_idem (b : Bool) :
    BaseUCom.bool_to_matrix b * BaseUCom.bool_to_matrix b = BaseUCom.bool_to_matrix b := by
  cases b
  · exact proj0_mul_proj0
  · exact proj1_mul_proj1

/-- The `|±⟩` cell is Hermitian — `H` is, and conjugation preserves it. -/
theorem pmMat_conjTranspose (b : Bool) : (pmMat b)ᴴ = pmMat b := by
  have hH : (hMatrix)ᴴ = hMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hMatrix, Matrix.conjTranspose_apply]
  unfold pmMat
  rw [rotation_H, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH,
      FormalRV.Framework.BaseUCom.bool_to_matrix_conjTranspose, Matrix.mul_assoc]

/-- …and idempotent — `H·H = 1` collapses the middle, then the cell's own idempotence. -/
theorem pmMat_idem (b : Bool) : pmMat b * pmMat b = pmMat b := by
  unfold pmMat
  rw [rotation_H]
  calc hMatrix * BaseUCom.bool_to_matrix b * hMatrix
          * (hMatrix * BaseUCom.bool_to_matrix b * hMatrix)
      = hMatrix * BaseUCom.bool_to_matrix b * (hMatrix * hMatrix)
          * BaseUCom.bool_to_matrix b * hMatrix := by
        simp [Matrix.mul_assoc]
    _ = hMatrix * (BaseUCom.bool_to_matrix b * BaseUCom.bool_to_matrix b) * hMatrix := by
        rw [hMatrix_mul_hMatrix, σi_eq_one]; simp [Matrix.mul_assoc]
    _ = hMatrix * BaseUCom.bool_to_matrix b * hMatrix := by rw [bool_to_matrix_idem]

/-- **A `|+⟩`/`|−⟩` band is a Hermitian idempotent** — the same toolbox as a
    computational-basis band, because both are `padBand`s.

`pmProj` is `H · P_b · H` and not the rank-1 `v * vᴴ`: with the latter a two-wire `|−⟩` band would
be `v_q (v_qᴴ v_q') v_q'ᴴ = ½ · v_q v_q'ᴴ`, which is neither Hermitian nor idempotent. -/
theorem pmBand_conjTranspose (dim : Nat) (ws : List Nat) (h : ws.Nodup) (minus : Bool) :
    (padBand dim ws (fun _ => pmMat minus))ᴴ = padBand dim ws (fun _ => pmMat minus) :=
  padBand_conjTranspose dim ws h _ (fun _ => pmMat_conjTranspose minus)

theorem pmBand_idem (dim : Nat) (ws : List Nat) (h : ws.Nodup) (minus : Bool) :
    padBand dim ws (fun _ => pmMat minus) * padBand dim ws (fun _ => pmMat minus)
      = padBand dim ws (fun _ => pmMat minus) :=
  padBand_idem dim ws h _ (fun _ => pmMat_idem minus)

/-- A gate on another wire commutes past a `|±⟩` projector, by `pad_u_disjoint_comm'`.
`pad_comm_minusProj` of `FormalRV/Examples/DJ/GadgetSpec.lean` is the case `minus := true`. -/
theorem pad_comm_pmProj (dim q c : Nat) (minus : Bool) (hqc : q ≠ c)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u dim q A * pmProj dim c minus = pmProj dim c minus * pad_u dim q A := by
  rw [pmProj_eq_pad]
  exact pad_u_disjoint_comm' dim q c _ _ hqc

/-- **The one denotation of a writer on the density rail.**  `⊗` is `*`. -/
noncomputable def Writer.proj (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    Writer → Square dim
  | .ketConst b band => bandProj dim (band.wires de fuel c) (fun _ => b)
  | .ketE e band     =>
      bandProj dim (band.wires de fuel c) (fun j => Nat.testBit (toN (SExpr.evalF de fuel c e)) j)
  | .ketPlus band    => padBand dim (band.wires de fuel c) (fun _ => pmMat false)
  | .ketMinus band   => padBand dim (band.wires de fuel c) (fun _ => pmMat true)
  | .tensor l r      => Writer.proj de fuel c dim l * Writer.proj de fuel c dim r

/-! ### §1d Every writer atom is a `padBand`

`scripts/checks/check_one_semantics.py` checks that no second definition of a band projector, a
`|±⟩` projector or a Born read-off is added to the library. -/

/-- Every writer atom's projector is a `padBand`.  Four arms, four `rfl`s. -/
theorem writer_ketConst_is_padBand (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (b : Bool) (band : Band) :
    Writer.proj de fuel c dim (.ketConst b band)
      = padBand dim (band.wires de fuel c) (fun _ => BaseUCom.bool_to_matrix b) := rfl

theorem writer_ketE_is_padBand (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (e : SExpr) (band : Band) :
    Writer.proj de fuel c dim (.ketE e band)
      = padBand dim (band.wires de fuel c)
          (fun j => BaseUCom.bool_to_matrix (Nat.testBit (toN (SExpr.evalF de fuel c e)) j)) := rfl

theorem writer_ketPlus_is_padBand (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (band : Band) :
    Writer.proj de fuel c dim (.ketPlus band)
      = padBand dim (band.wires de fuel c) (fun _ => pmMat false) := rfl

theorem writer_ketMinus_is_padBand (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (band : Band) :
    Writer.proj de fuel c dim (.ketMinus band)
      = padBand dim (band.wires de fuel c) (fun _ => pmMat true) := rfl

/-- …and `⊗` is multiplication, so a whole writer is a product of `padBand`s. -/
theorem writer_tensor_is_mul (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (l r : Writer) :
    Writer.proj de fuel c dim (.tensor l r)
      = Writer.proj de fuel c dim l * Writer.proj de fuel c dim r := rfl

/-- A `|−⟩` band and a `|e⟩` band are Hermitian, by the same theorem at different cells. -/
theorem writer_atom_conjTranspose (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (band : Band)
    (h : (band.wires de fuel c).Nodup) :
    ((Writer.proj de fuel c dim (.ketMinus band))ᴴ = Writer.proj de fuel c dim (.ketMinus band))
    ∧ (∀ e : SExpr, (Writer.proj de fuel c dim (.ketE e band))ᴴ
          = Writer.proj de fuel c dim (.ketE e band)) := by
  constructor
  · rw [writer_ketMinus_is_padBand]; exact pmBand_conjTranspose dim _ h true
  · intro e
    rw [writer_ketE_is_padBand]
    exact padBand_conjTranspose dim _ h _
      (fun j => FormalRV.Framework.BaseUCom.bool_to_matrix_conjTranspose _)

/-! ### §1e The channel preserves Hermiticity

The examples prove one-sided support statements: `ZeroAt dim q ρ` is `proj q dim false * ρ = ρ`.
`satisfiesWriter` below asks for a conjugation, `P * ρ * Pᴴ = ρ`. The second follows from the first
when `ρᴴ = ρ` (`stabilises_of_support`). `DensityMat` is `Square dim`
(`FormalRV/Core/DensitySem.lean`) and carries no physical constraint in its type, so Hermiticity has
to be propagated through the channel. -/

/-- **`c_eval` maps Hermitian to Hermitian.** -/
theorem c_eval_conjTranspose {dim : Nat} :
    ∀ (C : BaseCom dim) (ρ : DensityMat dim), ρᴴ = ρ → (c_eval C ρ)ᴴ = c_eval C ρ
  | Com.cskip, _, h => h
  | Com.embedU u, ρ, h => by
      show (uc_eval u * ρ * (uc_eval u)ᴴ)ᴴ = uc_eval u * ρ * (uc_eval u)ᴴ
      simp [Matrix.conjTranspose_mul, h, Matrix.mul_assoc]
  | Com.useq c₁ c₂, ρ, h => by
      show (c_eval c₂ (c_eval c₁ ρ))ᴴ = c_eval c₂ (c_eval c₁ ρ)
      exact c_eval_conjTranspose c₂ _ (c_eval_conjTranspose c₁ ρ h)
  | Com.meas n c₁ c₂, ρ, h => by
      have hp : ∀ b : Bool, (BaseUCom.proj n dim b * ρ * (BaseUCom.proj n dim b)ᴴ)ᴴ
          = BaseUCom.proj n dim b * ρ * (BaseUCom.proj n dim b)ᴴ := by
        intro b; simp [Matrix.conjTranspose_mul, h, Matrix.mul_assoc]
      show (c_eval c₁ _ + c_eval c₂ _)ᴴ = c_eval c₁ _ + c_eval c₂ _
      rw [Matrix.conjTranspose_add, c_eval_conjTranspose c₁ _ (hp true),
        c_eval_conjTranspose c₂ _ (hp false)]

/-- **A product of one-sided supports is a one-sided support.**  The `outcomes` companion of
`prod_stabilises`: an `outcomes` read is `trace (P * ρ)`, so what a proof needs there is `P * ρ = ρ`
and not the conjugation.  Both directions are needed because the two columns ask different
questions of the same band. -/
theorem prod_support {dim : Nat} (ρ : DensityMat dim) :
    ∀ (L : List (Square dim)), (∀ M ∈ L, M * ρ = ρ) → L.prod * ρ = ρ
  | [], _ => by simp
  | x :: t, h => by
      have hx : x * ρ = ρ := h x (by simp)
      have ht : t.prod * ρ = ρ := prod_support ρ t (fun M hM => h M (by simp [hM]))
      rw [List.prod_cons, Matrix.mul_assoc, ht, hx]

/-- …so a band supports as soon as each of its cells does. -/
theorem padBand_support (dim : Nat) (ws : List Nat) (M : Nat → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : DensityMat dim) (h : ∀ p ∈ ws.zipIdx, pad_u dim p.1 (M p.2) * ρ = ρ) :
    padBand dim ws M * ρ = ρ := by
  rw [padBand_eq_prod]
  refine prod_support ρ _ ?_
  intro P hP
  simp only [padFactors, List.mem_map] at hP
  obtain ⟨p, hp, rfl⟩ := hP
  exact h p hp

/-- `pureOf dim f` is Hermitian: it is `v * vᴴ`, and `(v * vᴴ)ᴴ = v * vᴴ`. -/
theorem pureOf_conjTranspose (dim : Nat) (f : BasisFn) :
    (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)ᴴ
      = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f := by
  show (f_to_vec dim f * (f_to_vec dim f)ᴴ)ᴴ = f_to_vec dim f * (f_to_vec dim f)ᴴ
  simp [Matrix.conjTranspose_mul]

/-- One-sided support gives the conjugation form: if `P * ρ = ρ` and both `P` and `ρ` are Hermitian,
then `P * ρ * Pᴴ = ρ`. Idempotence and positivity are not needed. -/
theorem stabilises_of_support {dim : Nat} (P : Square dim) (ρ : DensityMat dim)
    (hP : Pᴴ = P) (hρ : ρᴴ = ρ) (h : P * ρ = ρ) : P * ρ * Pᴴ = ρ := by
  have hright : ρ * P = ρ := by
    have h2 := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul, hρ, hP] at h2
  rw [hP, h, hright]

/-- If every cell of a band supports `ρ` from the left, the band stabilises `ρ`, which is the form
of `satisfiesWriter`. The cells and `ρ` must be Hermitian. No `Nodup` is needed. -/
theorem padBand_stabilises_of_support (dim : Nat) (ws : List Nat)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ j, (M j)ᴴ = M j)
    (ρ : DensityMat dim) (hρ : ρᴴ = ρ)
    (hcell : ∀ p ∈ ws.zipIdx, pad_u dim p.1 (M p.2) * ρ = ρ) :
    padBand dim ws M * ρ * (padBand dim ws M)ᴴ = ρ := by
  refine padBand_stabilises dim ws M ρ (fun p hp => ?_)
  exact stabilises_of_support _ ρ (by rw [pad_u_conjTranspose, hM]) hρ (hcell p hp)

/-- An `assumes {{ |0⟩_q[…] }}` prepares the all-zeros pure state. This is not `rfl`: `Ket.denote`
returns a list, and the writer's assignment is an update of the ambient `fun _ => false`, so the
proof needs `funext` and the sum of a singleton. -/
theorem toVec_ketConst_false (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (band : Band) :
    Ket.toVec de fuel c dim (.w (.ketConst false band)) = f_to_vec dim (fun _ => false) := by
  have h : (band.wires de fuel c).foldl (fun g w => setAt g w false) (fun _ => false)
      = (fun _ => false) :=
    funext (fun i => foldl_setAt_false_forall _ _ (fun _ => rfl) i)
  show (List.map (fun p => p.1 • f_to_vec dim p.2)
    [((1 : ℂ), (band.wires de fuel c).foldl (fun g w => setAt g w false) (fun _ => false))]).sum = _
  rw [h]
  simp

/-- A pure state `v * vᴴ` is Hermitian. -/
theorem outer_conjTranspose {dim : Nat} (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (v * vᴴ)ᴴ = v * vᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- `{{ w }}` means that the state is stabilised by `w`'s projector. The clauses A1 and A2 of `dj_A`
have this form. -/
noncomputable def satisfiesWriter (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (w : Writer) (ρ : DensityMat dim) : Prop :=
  let P := Writer.proj de fuel c dim w
  P * ρ * Pᴴ = ρ

/-- One-sided support gives `satisfiesWriter`, for every writer.

`P σ Pᴴ = σ` follows from `P σ = σ` and `σᴴ = σ` by transposing the first, for any `P`. So an
`ensures {{ w }}` needs two facts: the one-sided support, and Hermiticity of the state, which
`outer_conjTranspose` gives for a pure state. -/
theorem satisfiesWriter_of_support (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (w : Writer) (σ : DensityMat dim)
    (hσ : σᴴ = σ)
    (hone : Writer.proj de fuel c dim w * σ = σ) :
    satisfiesWriter de fuel c dim w σ := by
  show Writer.proj de fuel c dim w * σ * (Writer.proj de fuel c dim w)ᴴ = σ
  have hright : σ * (Writer.proj de fuel c dim w)ᴴ = σ := by
    have := congrArg Matrix.conjTranspose hone
    rwa [Matrix.conjTranspose_mul, hσ] at this
  rw [Matrix.mul_assoc, hright, hone]

/-- One-sided support on every wire of a band gives `satisfiesWriter` for `|b⟩` on that band, at the
output of a channel. `c_eval_conjTranspose` derives the Hermiticity of the output from that of the
input. -/
theorem satisfiesWriter_ketConst_of_support (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (band : Band) (b : Bool) (C : BaseCom dim) (ρ : DensityMat dim) (hρ : ρᴴ = ρ)
    (hcell : ∀ q ∈ band.wires de fuel c,
      BaseUCom.proj q dim b * c_eval C ρ = c_eval C ρ) :
    satisfiesWriter de fuel c dim (.ketConst b band) (c_eval C ρ) := by
  show Writer.proj de fuel c dim (.ketConst b band) * c_eval C ρ
      * (Writer.proj de fuel c dim (.ketConst b band))ᴴ = c_eval C ρ
  rw [writer_ketConst_is_padBand]
  refine padBand_stabilises_of_support dim _ _
    (fun _ => FormalRV.Framework.BaseUCom.bool_to_matrix_conjTranspose b) _
    (c_eval_conjTranspose C ρ hρ) (fun p hp => ?_)
  have hmap : (band.wires de fuel c).zipIdx.map Prod.fst = band.wires de fuel c := by simp
  exact hcell p.1 (by rw [← hmap]; exact List.mem_map_of_mem hp)

/-- The same for a value band, `ensures {{ |u⟩_q[lo,hi) }}`. The bit `Nat.testBit V i` differs from
wire to wire, so the fact needed per wire is `proj q dim (Nat.testBit V i) * σ = σ`, at the wire's
own index `i` in the band. -/
theorem satisfiesWriter_ketE_of_support (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (band : Band) (e : SExpr) (C : BaseCom dim) (ρ : DensityMat dim) (hρ : ρᴴ = ρ)
    (hcell : ∀ p ∈ (band.wires de fuel c).zipIdx,
      BaseUCom.proj p.1 dim (Nat.testBit (toN (SExpr.evalF de fuel c e)) p.2) * c_eval C ρ
        = c_eval C ρ) :
    satisfiesWriter de fuel c dim (.ketE e band) (c_eval C ρ) := by
  show Writer.proj de fuel c dim (.ketE e band) * c_eval C ρ
      * (Writer.proj de fuel c dim (.ketE e band))ᴴ = c_eval C ρ
  rw [writer_ketE_is_padBand]
  exact padBand_stabilises_of_support dim _ _
    (fun j => FormalRV.Framework.BaseUCom.bool_to_matrix_conjTranspose
      (Nat.testBit (toN (SExpr.evalF de fuel c e)) j)) _
    (c_eval_conjTranspose C ρ hρ) hcell

/-! ## §1c The subsystem projector of a general ket

`specTriple`'s `| none =>` arm cannot be a full `dim`-wide density equality: `Assertion.toVec`
pads every unnamed wire with `|0⟩`, so a block that measures, and leaves a mixture on its record
band, could not satisfy it. `StabArm.gp_strict_arm_is_false`
(`FormalRV/Examples/Primer/StabArm.lean`) refutes the equality for `gadgetPaper` of `primer.prog`. A
ket assertion constrains only the band it names.

This section constructs an operator with that meaning, `ketProj`. `specTriple` uses
`satisfiesKetStab` of §1c′ instead, because the kets of a specification need not be normalised.

`Assertion.toVec` yields `v = ψ ⊗ |0…0⟩` on
(named, unnamed).  Flipping the unnamed wires by a mask `k` sends `v` to `ψ ⊗ |k⟩`, and those are
orthonormal across `k`, so

    Pψ ⊗ I  =  Σ_k  X_k |v⟩⟨v| X_k          (k over assignments to the unnamed wires)

which is built entirely from `padBand`.  A rank-one projector would not do: it cannot stabilise a
mixture.  The `⊗ I` leaves the unnamed wires free, as `Writer.proj` does for a bare writer. -/

/-- the wires of `[0,dim)` an assertion does not name. -/
noncomputable def restWires (dim : Nat) (ws : List Nat) : List Nat :=
  (List.range dim).filter (fun w => decide (w ∉ ws))

/-- `restWires dim ws = (List.range dim).filter (· ∉ ws)`, so membership is exactly
    "`< dim` and not named". -/
theorem mem_restWires (dim : Nat) (ws : List Nat) (w : Nat) :
    w ∈ restWires dim ws ↔ (w < dim ∧ w ∉ ws) := by
  simp [restWires, List.mem_filter, List.mem_range]

/-- two wire lists with the same members leave the same rest-set. -/
theorem restWires_congr {dim : Nat} {ws ws' : List Nat} (h : ∀ w, w ∈ ws ↔ w ∈ ws') :
    restWires dim ws = restWires dim ws' := by
  unfold restWires
  apply List.filter_congr
  intro w _
  simp only [h w]

/-! ### §1c′ Forgetting the unnamed wires

The `| none =>` arm of `specTriple` compares two states after forgetting the wires that the
assertion does not name. Forgetting a wire is written as `Com.meas w X cskip`: measure it, and flip
it on outcome `1`. The result is `Tr_w(ρ) ⊗ |0⟩⟨0|`, so the measurement semantics is enough and no
partial trace is defined. -/

/-- reset one wire, out of the measurement semantics that is already there. -/
noncomputable def resetAt (dim w : Nat) : BaseCom dim :=
  Com.meas w (Com.embedU (BaseUCom.X w)) Com.cskip

/-- reset a list of wires, left to right. -/
noncomputable def resetChain (dim : Nat) : List Nat → BaseCom dim
  | []     => Com.cskip
  | w :: t => Com.useq (resetAt dim w) (resetChain dim t)

/-- **Forget a set of wires.**  `Tr_rs(ρ) ⊗ |0…0⟩⟨0…0|`, written as a `BaseCom`. -/
noncomputable def forgetRest (dim : Nat) (rs : List Nat) (ρ : DensityMat dim) : DensityMat dim :=
  c_eval (resetChain dim rs) ρ

theorem forgetRest_nil (dim : Nat) (ρ : DensityMat dim) : forgetRest dim [] ρ = ρ := rfl

theorem forgetRest_cons (dim w : Nat) (t : List Nat) (ρ : DensityMat dim) :
    forgetRest dim (w :: t) ρ = forgetRest dim t (c_eval (resetAt dim w) ρ) := rfl

theorem forgetRest_smul (dim : Nat) (rs : List Nat) (k : ℂ) (ρ : DensityMat dim) :
    forgetRest dim rs (k • ρ) = k • forgetRest dim rs ρ :=
  FormalRV.Framework.BaseCom.c_eval_smul _ _ _

theorem forgetRest_add (dim : Nat) (rs : List Nat) (ρ σ : DensityMat dim) :
    forgetRest dim rs (ρ + σ) = forgetRest dim rs ρ + forgetRest dim rs σ :=
  FormalRV.Framework.BaseCom.c_eval_add _ _ _

/-- Forgetting wires sends `0` to `0`. -/
theorem forgetRest_zero (dim : Nat) (rs : List Nat) :
    forgetRest dim rs (0 : DensityMat dim) = 0 :=
  FormalRV.Framework.BaseCom.c_eval_zero _

/-- **The reset cell, as two Kraus pads.** -/
theorem c_eval_resetAt (dim w : Nat) (ρ : DensityMat dim) :
    c_eval (resetAt dim w) ρ
      = pad_u dim w (σx * BaseUCom.bool_to_matrix true) * ρ
          * pad_u dim w (BaseUCom.bool_to_matrix true * σx)
        + pad_u dim w (BaseUCom.bool_to_matrix false) * ρ
          * pad_u dim w (BaseUCom.bool_to_matrix false) := by
  have hX : uc_eval (BaseUCom.X w : BaseUCom dim) = pad_u dim w σx := by
    show ueval_r dim w BaseUCom.U_X = _
    simp only [BaseUCom.U_X, ueval_r]
    rw [rotation_X]
  have hσ : (σx : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = σx := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  show c_eval (Com.embedU (BaseUCom.X w))
        (BaseUCom.proj w dim true * ρ * (BaseUCom.proj w dim true)ᴴ)
      + c_eval (Com.cskip : BaseCom dim)
        (BaseUCom.proj w dim false * ρ * (BaseUCom.proj w dim false)ᴴ) = _
  rw [FormalRV.Framework.BaseCom.c_eval_embedU, FormalRV.Framework.BaseCom.c_eval_skip,
    FormalRV.Framework.BaseUCom.proj_conjTranspose, FormalRV.Framework.BaseUCom.proj_conjTranspose,
    hX, pad_u_conjTranspose, hσ]
  rw [← pad_u_mul_pad_u dim w (BaseUCom.bool_to_matrix true) σx,
    ← pad_u_mul_pad_u dim w σx (BaseUCom.bool_to_matrix true)]
  simp only [proj_eq_pad, Matrix.mul_assoc]

/-- **The reset cell is blind to an `X` on its own wire.** -/
theorem resetAt_blind_to_X (dim w : Nat) (ρ : DensityMat dim) :
    c_eval (resetAt dim w) (pad_u dim w σx * ρ * pad_u dim w σx)
      = c_eval (resetAt dim w) ρ := by
  have h1 : σx * BaseUCom.bool_to_matrix true * σx = BaseUCom.bool_to_matrix false := by
    show σx * proj1 * σx = proj0
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [σx, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : σx * BaseUCom.bool_to_matrix false = BaseUCom.bool_to_matrix true * σx := by
    show σx * proj0 = proj1 * σx
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [σx, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ : σx * (BaseUCom.bool_to_matrix true * σx) = BaseUCom.bool_to_matrix false := by
    rw [← Matrix.mul_assoc]; exact h1
  rw [c_eval_resetAt, c_eval_resetAt, pad_sandwich, pad_sandwich, h1, hσ,
    proj0_σx_eq, h0, add_comm]

/-- **A wire already at `|0⟩` is untouched by its reset.** -/
theorem resetAt_of_support (dim w : Nat) (ρ : DensityMat dim) (hρ : ρᴴ = ρ)
    (h : BaseUCom.proj w dim false * ρ = ρ) :
    c_eval (resetAt dim w) ρ = ρ := by
  have h1 : BaseUCom.proj w dim true * ρ = 0 := by
    conv_lhs => rw [← h]
    rw [proj_eq_pad, proj_eq_pad, ← Matrix.mul_assoc, pad_u_mul_pad_u]
    show pad_u dim w (proj1 * proj0) * ρ = 0
    rw [proj1_mul_proj0, pad_u_zero, Matrix.zero_mul]
  rw [c_eval_resetAt]
  have e1 : pad_u dim w (σx * BaseUCom.bool_to_matrix true) * ρ = 0 := by
    rw [← pad_u_mul_pad_u dim w (BaseUCom.bool_to_matrix true) σx, Matrix.mul_assoc]
    rw [show pad_u dim w (BaseUCom.bool_to_matrix true) = BaseUCom.proj w dim true from rfl, h1,
      Matrix.mul_zero]
  rw [e1, Matrix.zero_mul, zero_add]
  show BaseUCom.proj w dim false * ρ * BaseUCom.proj w dim false = ρ
  have hs := stabilises_of_support (BaseUCom.proj w dim false) ρ
    (FormalRV.Framework.BaseUCom.proj_conjTranspose w dim false) hρ h
  rwa [FormalRV.Framework.BaseUCom.proj_conjTranspose] at hs

/-- **A state already `|0⟩` on every forgotten wire is a fixed point.** -/
theorem forgetRest_of_support (dim : Nat) :
    ∀ (rs : List Nat) (ρ : DensityMat dim), ρᴴ = ρ →
      (∀ w ∈ rs, BaseUCom.proj w dim false * ρ = ρ) → forgetRest dim rs ρ = ρ
  | [],     _, _,  _ => rfl
  | w :: t, ρ, hρ, h => by
      rw [forgetRest_cons, resetAt_of_support dim w ρ hρ (h w (by simp))]
      exact forgetRest_of_support dim t ρ hρ (fun u hu => h u (by simp [hu]))

/-- **`{{ ket }}` means: equal after forgetting the wires the `ensures` never names.**

    A ket names a band, and a ket assertion constrains only that band. This is weaker than the
    density equality (`satisfiesKetStab_of_eq`). -/
noncomputable def satisfiesKetStab (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (ρ : DensityMat dim) : Prop :=
  let rs := restWires dim (Ket.wires de fuel c kt)
  forgetRest dim rs ρ
    = forgetRest dim rs (Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ)

/-- When the ket names every wire, `satisfiesKetStab` is the density equality. -/
theorem satisfiesKetStab_eq_full (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (ρ : DensityMat dim) (h : restWires dim (Ket.wires de fuel c kt) = []) :
    satisfiesKetStab de fuel c dim kt ρ
      ↔ ρ = Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ := by
  show forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt)) _ ↔ _
  rw [h]
  exact Iff.rfl

/-- The density equality implies `satisfiesKetStab`. -/
theorem satisfiesKetStab_of_eq (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (ρ : DensityMat dim)
    (h : ρ = Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ) :
    satisfiesKetStab de fuel c dim kt ρ :=
  congrArg _ h

/-- the X-mask flipping exactly the rest-wires selected by the bits of `k`. -/
noncomputable def xMask (dim : Nat) (rs : List Nat) (k : Nat) : Square dim :=
  padBand dim rs (fun j => if Nat.testBit k j then σx else 1)

/-- **The subsystem operator of a general ket** — rank-one on the wires it names, free
elsewhere.

It is a projector only for a normalised ket. A `∀α` block quantifies over an arbitrary `α : ℕ → ℂ`,
including `α = 0`, so its `toVec` has no normalisation. For this reason `specTriple` uses
`satisfiesKetStab` and not this operator. -/
noncomputable def ketProj (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (kt : Ket) :
    Square dim :=
  let v  := Ket.toVec de fuel c dim kt
  let rs := restWires dim (Ket.wires de fuel c kt)
  ∑ k ∈ Finset.range (2 ^ rs.length), xMask dim rs k * (v * vᴴ) * xMask dim rs k

/-- The state is stabilised by `ketProj`, as `satisfiesWriter` asks for a bare writer. `specTriple`
does not use this form. -/
noncomputable def satisfiesKet (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (ρ : DensityMat dim) : Prop :=
  let P := ketProj de fuel c dim kt
  P * ρ * Pᴴ = ρ

/-- One-sided support gives `satisfiesKet`. The argument is that of `satisfiesWriter_of_support`,
and it holds for any `P`. -/
theorem satisfiesKet_of_support (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (σ : DensityMat dim) (hσ : σᴴ = σ)
    (hone : ketProj de fuel c dim kt * σ = σ) :
    satisfiesKet de fuel c dim kt σ := by
  show ketProj de fuel c dim kt * σ * (ketProj de fuel c dim kt)ᴴ = σ
  have hright : σ * (ketProj de fuel c dim kt)ᴴ = σ := by
    have := congrArg Matrix.conjTranspose hone
    rwa [Matrix.conjTranspose_mul, hσ] at this
  rw [Matrix.mul_assoc, hright, hone]

/-- An assertion whose ket is a bare writer — the common case, and the only one with a
    projector meaning.  `none` when the ket is a genuine superposition. -/
def Assertion.asWriter (a : Assertion) : Option Writer :=
  match a.ket with
  | .w x => some x
  | _    => none

/-! ## §2 The five columns, as one obligation -/

/-- The semantic column, `assumes` ⟹ `ensures`: run the channel on the state that the `assumes`
prepares, and the result satisfies the `ensures`. A bare writer is read by `satisfiesWriter` and a
general ket by `satisfiesKetStab`. Both constrain only the band that the assertion names. The equality
`c_eval C ⟦assumes⟧ = ⟦ensures⟧` would be too strong for a program with records: its right-hand side has
`|0⟩` on every wire that the assertion does not name, whatever the program recorded there.

If the `assumes` or the `ensures` line is missing, the obligation is `False`, so a block without
them does not count as satisfied. -/
noncomputable def specTriple (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  -- The block's `∀` prefix is part of the claim. `SpecBlock.binders` holds the `∀ u < e .` and
  -- `∀α .` prefix, and `underBinders` applies it here as `SpecBlock.pre` does for `requires`. Read
  -- in the caller's `Ctx`, an unbound `u` would evaluate to `0`. For a block without binders this
  -- is the identity, by definition.
  underBinders de fuel b.binders c (fun c =>
  match b.assumes, b.ensures with
  | some pre, some post =>
      let ρin := Assertion.toVec de fuel c dim pre * (Assertion.toVec de fuel c dim pre)ᴴ
      match Assertion.asWriter post with
      -- a bare writer names a band, so it constrains that band and nothing else.
      | some w => satisfiesWriter de fuel c dim w (c_eval C ρin)
      -- a general ket names a band too, so it constrains that band after forgetting the rest.
      -- Not a full `dim`-wide density equality: `Assertion.toVec` pads every wire the assertion
      --   does not name with `|0⟩` — including the record band — so for any block that measures
      --   the equality is false (§1c; `StabArm.gp_strict_arm_is_false` refutes it at every `n`,
      --   on every non-zero input).  This arm is weaker than the equality
      --   (`satisfiesKetStab_of_eq`).
      | none   => satisfiesKetStab de fuel c dim post.ket (c_eval C ρin)
  | _, _ => False)

/-- The `R` column: the parsed `resource` keys against the walk that prices the ground circuit.
    Only the five `Cost` keys are checked here; `depth`/`width`/`ops`/`qubits`/`toffdepth` live
    on `Layering` and are a separate obligation, exactly as `GadgetSpec` splits `R_count` from
    `R_depth`. -/
noncomputable def specCostOK (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (cost : Cost) : Prop :=
  ∀ k v, (k, v) ∈ b.resource →
    match k with
    | .toffoli  => (cost.toff  : ℤ) = toI (SExpr.evalF de fuel c v)
    | .t        => (cost.t     : ℤ) = toI (SExpr.evalF de fuel c v)
    | .clifford => (cost.cliff : ℤ) = toI (SExpr.evalF de fuel c v)
    | .rot      => (cost.rot   : ℤ) = toI (SExpr.evalF de fuel c v)
    | .meas     => (cost.meas  : ℤ) = toI (SExpr.evalF de fuel c v)
    | _         => True

/-! `specSat` — the whole obligation — is in `ProgramSatisfiesItsSpec.lean`.  It reads the
`outcomes` column, whose checker is §3 below; its docstring says why that conjunct is needed. -/

/-! ## §3 `outcomes`: the Born read-off

`ensures` and `outcomes` are different claims with different proofs. The first is about the state,
the second about the probability of a reading, as in `outcomes Pr[c[0,n) = a] = 1` of Deutsch-Jozsa.
An `outcomes` line may also state a bound, as Shor's does with `≥`, so it carries a `CmpOp`.

The read-offs that the examples use are tied to `bandReadsProb` by
`dj_probAllRecordsZero_is_bandReadsProb` and `grover_readsProb_eq`. -/

/-- **The one born read-off.**  `Pr[ band = v ]`, LSB-first, reusing `bandProj` — so the
    projector a `ket` denotes and the projector a `Pr[…]` measures are the same object. -/
noncomputable def bandReadsProb (dim : Nat) (ws : List Nat) (v : Nat) (ρ : DensityMat dim) : ℂ :=
  Matrix.trace (bandProj dim ws (fun j => Nat.testBit v j) * ρ)

/-- A supported band reads the trace of the state, so `Pr[ … ] = 1` on a state of trace one. A Born
read is `trace (P * ρ)`, so it needs the one-sided `P * ρ = ρ` (`prod_support`), where an `ensures`
needs the conjugation `P * ρ * Pᴴ = ρ`. -/
theorem bandReadsProb_of_support (dim : Nat) (ws : List Nat) (v : Nat) (ρ : DensityMat dim)
    (h : bandProj dim ws (fun j => Nat.testBit v j) * ρ = ρ) :
    bandReadsProb dim ws v ρ = Matrix.trace ρ := by
  unfold bandReadsProb
  rw [h]

/-- The projector that a ket denotes is the projector that a `Pr[…]` measures: the Born read of a
band at `v` is the trace against `Writer.proj` of `|v⟩` on that band. -/
theorem born_reads_exactly_what_the_ket_denotes (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (v : Nat) (band : Band) (ρ : DensityMat dim) :
    bandReadsProb dim (band.wires de fuel c) v ρ
      = Matrix.trace (Writer.proj de fuel c dim (.ketE (.lit v) band) * ρ) := by
  simp [bandReadsProb, Writer.proj, bandProj, toN, toI, SExpr.evalF]

/-- **The record slots a `Pr[ P ]` line samples — the maximum band *extent*.**

The window `eventProb` samples is `[recBase, recBase + w)` and the predicate is evaluated at
`regs := Nat.testBit v ·`, so a band written `c[lo, hi)` reads bit `lo + st*j` of `v`
(`SExpr.evalF`'s `.bandRead` arm uses `lo` raw, with no `recBase` shift).  So `w` is the extent,
the maximum over the predicate's own `c`-bands of `hi`, not the width `hi - lo`: with the width, a
band whose base reaches its own width would address bits `v` does not have, `v < 2 ^ w` would force
them all `false`, and `eventProb` would be identically `0` (`eventWidthByMaxBandWidth` below is
that reading).

With the extent every slot any band names is inside the window
(`eventWidth_covers_every_slot_a_nonempty_band_names`), and the window's wire at position `lo + j`
is exactly the wire `Band.wires` gives that band in the sister arm `Outcomes.prCmp`
(`eventProb_window_contains_the_prCmp_wires`), so the two arms of `outcomes` read one register.
At `lo = 0` the two readings agree (`eventProb_is_unchanged_when_every_band_starts_at_zero`). -/
noncomputable def eventWidth (de : DefEnv) (fuel : Nat) (c : Ctx) (pr : SProp') : Nat :=
  (pr.cBands.map (fun b => toN (SExpr.evalF de fuel c b.2))).foldl Nat.max 0

/-- The largest band width `hi - lo`, defined as a contrast to `eventWidth`. The two agree when
every band starts at `0` (`eventWidthByMaxBandWidth_eq_eventWidth_of_zero_bases`), and
`the_two_readings_disagree_off_zero` gives a predicate at which they differ. -/
noncomputable def eventWidthByMaxBandWidth (de : DefEnv) (fuel : Nat) (c : Ctx)
    (pr : SProp') : Nat :=
  (pr.cBands.map (fun b =>
    toN (SExpr.evalF de fuel c b.2) - toN (SExpr.evalF de fuel c b.1))).foldl Nat.max 0

/-- **The filtered born sum over a window of `w` record slots.**

The window is `recBase + 0 … recBase + w - 1` — contiguous, and not "only the slots the bands
actually name", for two reasons:

* The correspondence between bits and slots. `bandProj` pairs position `j` of
  the wire list with bit `j` of `v`, while the predicate reads bit `lo + st*j` — an absolute slot
  index.  Only the contiguous list makes position `k` mean slot `k`; a compacted list would
  renumber every band base by however many unnamed slots lie below it.
* The sum is a probability. Over a contiguous window of `w` wires the
  projectors `{ bandProj ws (testBit v ·) }_{v < 2^w}` are pairwise orthogonal and sum to `1`, so
  the unfiltered sum is `trace ρ` and the filtered one lies in `[0, trace ρ]`.  With `|ws| = L < w`
  and `v` still ranging over `2 ^ w`, each projector would be visited `2 ^ (w - L)` times and the
  "probability" could exceed `1`.

A slot inside the window that no band names is simply marginalised over — it is summed on both
branches of the `if`, which is the correct treatment of a record slot the event does not mention. -/
noncomputable def eventProbAtWidth (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ : DensityMat dim) (pr : SProp') (w : Nat) : ℂ :=
  open Classical in
  ((List.range (2 ^ w)).map (fun v =>
    if SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr
    then bandReadsProb dim ((List.range w).map (fun j => c.recBase + j)) v ρ else 0)).sum

/-- **The characteristic projector of an event, as a probability.**

`Pr[ P ]` sums the band's Born weight over every reading `v` that satisfies `P`.  The predicate is
evaluated with the register set to `v` — which is what `Ctx.regs` and `SExpr.bandRead` exist for,
so `c[0,m)` inside `P` reads the value being summed over.

The band is the whole classical register `[0, rw)`.  A predicate may mention several `c` bands
(Shor's mentions `c[0,m)`), and taking the union is the only choice that does not depend on which
band the author wrote first — `eventWidth` is that union's extent. -/
noncomputable def eventProb (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ : DensityMat dim) (pr : SProp') : ℂ :=
  eventProbAtWidth de fuel c dim ρ pr (eventWidth de fuel c pr)

/-! ### §3a The window covers what the predicate reads -/

/-- every band's extent is at most the window width. -/
theorem le_eventWidth_of_mem (de : DefEnv) (fuel : Nat) (c : Ctx) (pr : SProp')
    (b : SExpr × SExpr) (hb : b ∈ pr.cBands) :
    toN (SExpr.evalF de fuel c b.2) ≤ eventWidth de fuel c pr := by
  have hself : ∀ (M : List Nat) (p : Nat), p ≤ M.foldl Nat.max p := by
    intro M
    induction M with
    | nil => intro p; exact Nat.le_refl p
    | cons x s ihm => intro p; exact Nat.le_trans (Nat.le_max_left p x) (ihm (Nat.max p x))
  have hgen : ∀ (L : List (SExpr × SExpr)) (init : Nat), b ∈ L →
      toN (SExpr.evalF de fuel c b.2)
        ≤ (L.map (fun x => toN (SExpr.evalF de fuel c x.2))).foldl Nat.max init := by
    intro L
    induction L with
    | nil => intro init hmem; simp at hmem
    | cons a t ih =>
        intro init hmem
        simp only [List.map_cons, List.foldl_cons]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact Nat.le_trans (Nat.le_max_right init (toN (SExpr.evalF de fuel c b.2)))
            (hself (t.map (fun x => toN (SExpr.evalF de fuel c x.2)))
              (Nat.max init (toN (SExpr.evalF de fuel c b.2))))
        · exact ih _ hmem'
  exact hgen pr.cBands 0 hb

/-- **Every slot a nonempty band names is inside the window.**  Under the `hi - lo` reading
(`eventWidthByMaxBandWidth`) a band based at `lo ≥ hi - lo` would name slots the window does not
contain, and the predicate would read `false` at every one of them. -/
theorem eventWidth_covers_every_slot_a_nonempty_band_names (de : DefEnv) (fuel : Nat) (c : Ctx)
    (pr : SProp') (b : SExpr × SExpr) (hb : b ∈ pr.cBands)
    (hne : toN (SExpr.evalF de fuel c b.1) < toN (SExpr.evalF de fuel c b.2)) :
    toN (SExpr.evalF de fuel c b.1) < eventWidth de fuel c pr :=
  Nat.lt_of_lt_of_le hne (le_eventWidth_of_mem de fuel c pr b hb)

/-- The two arms of `outcomes` read one register.  `Outcomes.prCmp` measures
`Band.wires`, which for a `c`-band is `recBase + lo + j`; `Outcomes.prPred` measures the window
this file builds.  Every wire of the first is a wire of the second — and at the matching position,
since window position `lo + j` carries bit `lo + j` of `v`, which is the bit `SExpr.bandRead`
reads. -/
theorem eventProb_window_contains_the_prCmp_wires (de : DefEnv) (fuel : Nat) (c : Ctx)
    (pr : SProp') (lo hi : SExpr) (hb : (lo, hi) ∈ pr.cBands) :
    ∀ x ∈ Band.wires de fuel c (Band.range Space.c lo hi),
      x ∈ (List.range (eventWidth de fuel c pr)).map (fun j => c.recBase + j) := by
  intro x hx
  have hxe : x ∈ (List.range (toN (SExpr.evalF de fuel c hi) - toN (SExpr.evalF de fuel c lo))).map
      (fun j => c.recBase + toN (SExpr.evalF de fuel c lo) + j) := hx
  rw [List.mem_map] at hxe
  obtain ⟨j, hj, rfl⟩ := hxe
  have hjlt : toN (SExpr.evalF de fuel c lo) + j < toN (SExpr.evalF de fuel c hi) := by
    have := List.mem_range.mp hj; omega
  refine List.mem_map.mpr ⟨toN (SExpr.evalF de fuel c lo) + j, List.mem_range.mpr ?_, by omega⟩
  exact Nat.lt_of_lt_of_le hjlt (le_eventWidth_of_mem de fuel c pr (lo, hi) hb)

/-- If no reading in the window satisfies the predicate, the event has probability `0`, for every
state. -/
theorem eventProbAtWidth_eq_zero_of_no_witness (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ : DensityMat dim) (pr : SProp') (w : Nat)
    (hno : ∀ v : Nat, v < 2 ^ w →
      ¬ SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr) :
    eventProbAtWidth de fuel c dim ρ pr w = 0 := by
  classical
  show ((List.range (2 ^ w)).map (fun v =>
      if SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr
      then bandReadsProb dim ((List.range w).map (fun j => c.recBase + j)) v ρ else 0)).sum = 0
  refine List.sum_eq_zero ?_
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  exact ite_eq_right (hno v (List.mem_range.mp hv))

/-- accumulating a nonnegative summand never decreases the accumulator. -/
theorem foldl_add_ge_init (g : Nat → Nat) : ∀ (L : List Nat) (acc : Nat),
    acc ≤ L.foldl (fun a j => a + g j) acc := by
  intro L
  induction L with
  | nil => intro acc; simp
  | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      exact le_trans (Nat.le_add_right acc (g x)) (ih _)

/-- …so the `j = 0` term is a lower bound for the whole fold. -/
theorem foldl_add_ge_head (g : Nat → Nat) (m : Nat) :
    g 0 ≤ (List.range (m + 1)).foldl (fun a j => a + g j) 0 := by
  rw [List.range_succ_eq_map]
  simp only [List.foldl_cons, Nat.zero_add, List.foldl_map]
  exact foldl_add_ge_init _ _ _

/-! ### §3a-anti A satisfying reading exists inside the window

`eventWidth_covers_every_slot_a_nonempty_band_names` says that the window reaches the base of a
nonempty band. The theorems below show that some reading in the window satisfies a conjunct
`band ≠ 0`, so such an event need not have probability `0`. The witness `2 ^ lo` sets the base bit
of the band and nothing else. -/

/-- If the base bit of a band is set, the band reads at least `1`, at any stride. Bit `j` of the
read sits at `lo + stride*j`, so `j = 0` is the base bit, and it contributes `2^0 = 1`.

The conclusion gives the value as a natural number, because `SProp'.holds` compares through `toI`,
and `x ≠ 0` in `ℂ` does not give `toI x ≠ 0`. -/
theorem bandRead_value_at_a_set_base_bit (de : DefEnv) (F : Nat) (c : Ctx)
    (sp : Space) (lo hi st : SExpr) (a b s : Nat)
    (hlo : SExpr.evalF de F c lo = ((a : Nat) : ℂ))
    (hhi : SExpr.evalF de F c hi = ((b : Nat) : ℂ))
    (hst : SExpr.evalF de F c st = ((s : Nat) : ℂ))
    (hs : 0 < s) (hab : a < b) (hreg : c.regs a = true) :
    ∃ V : Nat, SExpr.evalF de F c (SExpr.bandRead sp lo hi st) = ((V : Nat) : ℂ) ∧ 1 ≤ V := by
  have ha : toN (SExpr.evalF de F c lo) = a := by
    rw [hlo]; simp only [toN, toI_natCast, Int.toNat_natCast]
  have hb : toN (SExpr.evalF de F c hi) = b := by
    rw [hhi]; simp only [toN, toI_natCast, Int.toNat_natCast]
  have hsv : toN (SExpr.evalF de F c st) = s := by
    rw [hst]; simp only [toN, toI_natCast, Int.toNat_natCast]
  have hcount : 1 ≤ (b - a + s - 1) / s := by rw [Nat.one_le_div_iff hs]; omega
  obtain ⟨m, hm⟩ : ∃ m, (b - a + s - 1) / s = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hcount).symm⟩
  refine ⟨(List.range (m + 1)).foldl
      (fun acc j => acc + (if c.regs (a + s * j) then 2 ^ j else 0)) 0, ?_, ?_⟩
  · conv_lhs => rw [SExpr.evalF]
    simp only [ha, hb, hsv, hm]
    rw [ite_eq_right (by simp; omega)]
  · have := foldl_add_ge_head (fun j => if c.regs (a + s * j) then 2 ^ j else 0) m
    simpa [hreg] using this

/-- the reading is nonzero as a complex number… -/
theorem bandRead_ne_zero_at_a_set_base_bit (de : DefEnv) (F : Nat) (c : Ctx)
    (sp : Space) (lo hi st : SExpr) (a b s : Nat)
    (hlo : SExpr.evalF de F c lo = ((a : Nat) : ℂ))
    (hhi : SExpr.evalF de F c hi = ((b : Nat) : ℂ))
    (hst : SExpr.evalF de F c st = ((s : Nat) : ℂ))
    (hs : 0 < s) (hab : a < b) (hreg : c.regs a = true) :
    SExpr.evalF de F c (SExpr.bandRead sp lo hi st) ≠ 0 := by
  obtain ⟨V, hV, h1⟩ :=
    bandRead_value_at_a_set_base_bit de F c sp lo hi st a b s hlo hhi hst hs hab hreg
  rw [hV]; exact_mod_cast Nat.cast_ne_zero.mpr (by omega)

/-- …and nonzero through `toI`, which is the form `SProp'.cmp CmpOp.ne … (SExpr.lit 0)` compares. -/
theorem bandRead_toI_ne_zero_at_a_set_base_bit (de : DefEnv) (F : Nat) (c : Ctx)
    (sp : Space) (lo hi st : SExpr) (a b s : Nat)
    (hlo : SExpr.evalF de F c lo = ((a : Nat) : ℂ))
    (hhi : SExpr.evalF de F c hi = ((b : Nat) : ℂ))
    (hst : SExpr.evalF de F c st = ((s : Nat) : ℂ))
    (hs : 0 < s) (hab : a < b) (hreg : c.regs a = true) :
    toI (SExpr.evalF de F c (SExpr.bandRead sp lo hi st)) ≠ 0 := by
  obtain ⟨V, hV, h1⟩ :=
    bandRead_value_at_a_set_base_bit de F c sp lo hi st a b s hlo hhi hst hs hab hreg
  rw [hV, toI_natCast]; omega

/-- the reading that sets exactly the band's base bit and nothing else. -/
def baseBitReading (a : Nat) : Nat := 2 ^ a

/-- **The window contains a reading that satisfies a nonempty band's `≠ 0` conjunct.**

The reading is `2 ^ lo`. It is below `2 ^ eventWidth` by
`eventWidth_covers_every_slot_a_nonempty_band_names`, and the band reads a nonzero value there. -/
theorem eventWidth_admits_a_reading_that_sets_a_nonempty_bands_base
    (de : DefEnv) (F : Nat) (c : Ctx) (pr : SProp')
    (sp : Space) (lo hi st : SExpr) (a b s : Nat)
    (hmem : (lo, hi) ∈ pr.cBands)
    (hloc : toN (SExpr.evalF de F c lo) = a)
    (hhic : toN (SExpr.evalF de F c hi) = b)
    (hlo : SExpr.evalF de F { c with regs := fun k => Nat.testBit (baseBitReading a) k } lo
        = ((a : Nat) : ℂ))
    (hhi : SExpr.evalF de F { c with regs := fun k => Nat.testBit (baseBitReading a) k } hi
        = ((b : Nat) : ℂ))
    (hst : SExpr.evalF de F { c with regs := fun k => Nat.testBit (baseBitReading a) k } st
        = ((s : Nat) : ℂ))
    (hs : 0 < s) (hab : a < b) :
    baseBitReading a < 2 ^ eventWidth de F c pr ∧
      toI (SExpr.evalF de F { c with regs := fun k => Nat.testBit (baseBitReading a) k }
        (SExpr.bandRead sp lo hi st)) ≠ 0 := by
  have hcov : a < eventWidth de F c pr := by
    have := eventWidth_covers_every_slot_a_nonempty_band_names de F c pr (lo, hi) hmem
      (by simpa [hloc, hhic] using hab)
    simpa [hloc] using this
  refine ⟨Nat.pow_lt_pow_right (by norm_num) hcov, ?_⟩
  exact bandRead_toI_ne_zero_at_a_set_base_bit de F
    { c with regs := fun k => Nat.testBit (baseBitReading a) k } sp lo hi st a b s
    hlo hhi hst hs hab (by simp [baseBitReading])

/-! ### §3b The two widths agree when every band starts at `0` -/

/-- The largest band width is the extent whenever every band starts at `0`. -/
theorem eventWidthByMaxBandWidth_eq_eventWidth_of_zero_bases (de : DefEnv) (fuel : Nat) (c : Ctx)
    (pr : SProp') (hlo : ∀ b ∈ pr.cBands, toN (SExpr.evalF de fuel c b.1) = 0) :
    eventWidthByMaxBandWidth de fuel c pr = eventWidth de fuel c pr := by
  have hmap : (pr.cBands.map (fun b =>
        toN (SExpr.evalF de fuel c b.2) - toN (SExpr.evalF de fuel c b.1)))
      = pr.cBands.map (fun b => toN (SExpr.evalF de fuel c b.2)) := by
    refine List.map_congr_left ?_
    intro b hb
    rw [hlo b hb, Nat.sub_zero]
  show (pr.cBands.map (fun b =>
      toN (SExpr.evalF de fuel c b.2) - toN (SExpr.evalF de fuel c b.1))).foldl Nat.max 0 = _
  rw [hmap]
  rfl

/-- When every band of the predicate starts at `0`, the event probability computed with
`eventWidthByMaxBandWidth` is `eventProb`, at every state. The `outcomes` line of `Shor.prog` reads
`c[0, m)`, so it is of this kind. -/
theorem eventProb_is_unchanged_when_every_band_starts_at_zero (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (ρ : DensityMat dim) (pr : SProp')
    (hlo : ∀ b ∈ pr.cBands, toN (SExpr.evalF de fuel c b.1) = 0) :
    eventProbAtWidth de fuel c dim ρ pr (eventWidthByMaxBandWidth de fuel c pr)
      = eventProb de fuel c dim ρ pr := by
  rw [eventWidthByMaxBandWidth_eq_eventWidth_of_zero_bases de fuel c pr hlo]
  rfl

/-! ### §3c The two widths differ for a band that does not start at `0` -/

/-- A `≠ 0` conjunct on a `c`-band with a nonzero base: `c[5, 8)`, three slots from slot `5`. -/
def offsetBandPred : SProp' :=
  SProp'.cmp CmpOp.ne
    (SExpr.bandRead Space.c (SExpr.lit 5) (SExpr.lit 8) (SExpr.lit 1)) (SExpr.lit 0)

theorem offsetBandPred_cBands :
    offsetBandPred.cBands = [(SExpr.lit 5, SExpr.lit 8)] := by
  simp [offsetBandPred, SProp'.cBands, SExpr.cBands]

/-- At `c[5, 8)` the largest band width is `3` and the extent is `8`. The band lives in slots
`5, 6, 7`, outside a window of three slots. -/
theorem the_two_readings_disagree_off_zero (de : DefEnv) (fuel : Nat) (c : Ctx) :
    eventWidthByMaxBandWidth de fuel c offsetBandPred = 3
      ∧ eventWidth de fuel c offsetBandPred = 8 := by
  constructor
  · show (offsetBandPred.cBands.map (fun b =>
        toN (SExpr.evalF de fuel c b.2) - toN (SExpr.evalF de fuel c b.1))).foldl Nat.max 0 = 3
    rw [offsetBandPred_cBands]
    simp [SExpr.evalF, toN, toI]
  · show (offsetBandPred.cBands.map (fun b =>
        toN (SExpr.evalF de fuel c b.2))).foldl Nat.max 0 = 8
    rw [offsetBandPred_cBands]
    simp [SExpr.evalF, toN, toI]

/-- A band whose base is at least the largest band width names no slot in a window of that width.
Compare `eventWidth_covers_every_slot_a_nonempty_band_names`. -/
theorem the_old_window_missed_the_slots_an_offset_band_names (de : DefEnv) (fuel : Nat) (c : Ctx)
    (pr : SProp') (b : SExpr × SExpr)
    (hoff : eventWidthByMaxBandWidth de fuel c pr ≤ toN (SExpr.evalF de fuel c b.1)) :
    ∀ j : Nat, ¬ (toN (SExpr.evalF de fuel c b.1) + j
      < eventWidthByMaxBandWidth de fuel c pr) := by
  intro j; omega

noncomputable def outcomesHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ : DensityMat dim) : Outcomes → Prop
  | .none => True
  -- `relR`, not `rel`: a probability compared through `toI` is compared through `⌊·⌋`, and every
  -- probability below `1` floors to `0`.  See `outcomes_floored_was_vacuous` below.
  | .prCmp band val op bound =>
      CmpOp.relR op
        (bandReadsProb dim (band.wires de fuel c) (toN (SExpr.evalF de fuel c val)) ρ).re
        (SExpr.evalF de fuel c bound).re
  -- `Pr[ P ]` for an event — Shor's `Pr[ rFound(c[0,m), m, r, a, N) ] ≥ …`.  `P` is not a band
  -- read; it is a predicate on the reading.  Its characteristic projector is the sum of the
  -- band projectors at every value the predicate accepts, so the probability is that sum's Born
  -- weight.  `Classical.propDecidable`: `SProp'.holds` is `Prop`-valued and the sum must branch
  -- on it.  Noncomputable, like everything on this rail.
  | .prPred pr op bound =>
      CmpOp.relR op (eventProb de fuel c dim ρ pr).re (SExpr.evalF de fuel c bound).re
  | .and l r => outcomesHolds de fuel c dim ρ l ∧ outcomesHolds de fuel c dim ρ r

/-- Why `outcomesHolds` compares with `relR` and not with `rel`. A comparison through `toI` compares
floors, and every probability below `1` floors to `0`. At probability `1/2` and bound `0` the
floored comparison holds and the real one fails. Under it, Grover's line
`Pr[c[0,n) = s] = groverProb(n,k)` would hold whenever both sides are below `1`. -/
theorem outcomes_floored_was_vacuous :
    CmpOp.rel .eq (toI ((1 : ℂ)/2)) (toI ((0 : ℂ))) ∧ ¬ CmpOp.relR .eq ((1 : ℝ)/2) 0 := by
  constructor
  · show toI ((1 : ℂ)/2) = toI ((0 : ℂ))
    norm_num [toI]
  · intro h
    norm_num at h

/-- The `outcomes` column of a block.  `CmpOp` is carried, not assumed `=`: Shor's line is `≥`,
    and a meaning that hard-coded equality would be unprovable for it. -/
noncomputable def specOutcomes (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (ρ : DensityMat dim) : Prop :=
  outcomesHolds de fuel c dim ρ b.outcomes

/-- **The `outcomes` column, at a channel** — `specOutcomes` takes an output density
    matrix; this runs the block's own `assumes` through `C` to produce one, under the block's `∀`
    prefix (the same binder discipline `specTriple` uses).

    A block with an `outcomes` line but no `assumes` has no input state to read it against, so
    it is ill-formed; that is the `| none` arm.  A block with no `outcomes` line is vacuously fine
    — `outcomesHolds .none = True`. -/
noncomputable def specOutcomesOf (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c (fun c' =>
    -- The block's own `requires` guards this column; without it the column is false, not
    --   merely weak.  `underBinders` re-quantifies the block's `∀ r < N` here, independently of
    --   the one `SpecBlock.pre` applies — and `pre`'s consequent never mentions `r`.  Unguarded,
    --   the obligation would be "for every j < N, Pr[ ofPost(…) = j ] ≥ 4e⁻²/(π²(log₂N)⁴)", and
    --   `ofPost` returns `0` or a genuine order, so at any unattained `j` the probability is
    --   exactly `0` against a strictly positive bound.
    -- `.guard` is the requires' antecedent, not the requires: at a `j` where the antecedent is
    -- false the whole implication is true, so guarding on it would exclude nothing. A block whose
    -- `requires` is not an implication guards on `tt`.
    SProp'.holds de fuel c' b.requires.guard →
    match b.assumes with
    | some pre =>
        specOutcomes b de fuel c' dim
          (c_eval C (Assertion.toVec de fuel c' dim pre
            * (Assertion.toVec de fuel c' dim pre)ᴴ))
    | none => b.outcomes = Outcomes.none)

/-! ### The classical column — `c[lo, hi) = e`, and why it is its own column

A record is not a quantum state.  Writing it as a ket (`|v⟩_c[…]`) denotes the right object — a
projector onto the computational-basis subspace where those wires read `v` — but the notation
signals a superposition that a classical register cannot be in, and it puts a classical fact inside
the quantum assertion.  `Assertion.creg` is the separate, equational column; this is its meaning.

Its content is a support statement, which is exactly what a Born read consumes
(`bandReadsProb_of_support`) — so a block that states its record in `ensures` owes nothing extra
for the deterministic half of its `outcomes` column. -/

/-- one classical clause: the band's projector at the clause's value fixes the state. -/
noncomputable def cregHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (rho : DensityMat dim) (cs : List (Band × SExpr)) : Prop :=
  ∀ p ∈ cs, bandProj dim ((p.1).wires de fuel c)
      (fun j => Nat.testBit (toN (SExpr.evalF de fuel c p.2)) j) * rho = rho

/-- The `ensures`' classical column, at a channel, under the block's `∀` prefix as in `specTriple`
and `specOutcomesOf`. A block that names no record has `creg = []`, and for it this is vacuously
true. -/
noncomputable def specCregOf (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c (fun c' =>
    match b.assumes, b.ensures with
    | some pre, some post =>
        cregHolds de fuel c' dim
          (c_eval C (Assertion.toVec de fuel c' dim pre
            * (Assertion.toVec de fuel c' dim pre)ᴴ)) post.creg
    | _, _ => True)

/-- The context that a block's columns are evaluated at: its variables, and its record base from the
unit's declared `q:` width, which `SpecBlock.qWidth` parses. Without `rbase`, every `c`-space band
would be offset by `0` instead of by the declared width. If `qWidth` is `none`, `rbase` is `0`. -/
noncomputable def blockCtx (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (dim : Nat) (env : VarEnv) : Ctx :=
  { vars := ("dim", ((dim : Nat) : ℂ)) :: env.map (fun p => (p.1, ((p.2 : Nat) : ℂ))),
    rbase := match b.qWidth with
      | some w => toN (SExpr.evalF de fuel
          { vars := ("dim", ((dim : Nat) : ℂ)) :: env.map (fun p => (p.1, ((p.2 : Nat) : ℂ))) } w)
      | none   => 0 }

/-! `specSat`, the whole obligation, is in `FormalRV/QParamSpec/ProgramSatisfiesItsSpec.lean`. It
uses `specLayeringOK` (the `depth` and `toffdepth` keys) and `resourceIsFullyMeant`, which are in
`QParamLayering`, and that module imports this one. -/

/-! ## §V The triple is not vacuous -/

/-- A block without `assumes` and without binders is not satisfied by any circuit. With a default of
`True`, a block that states only `requires` would hold of every circuit. -/
theorem triple_fails_without_assumes
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hb : b.binders = []) (h : b.assumes = none) : ¬ specTriple b de fuel c dim C := by
  unfold specTriple
  rw [hb, h]
  cases b.ensures.bind Assertion.asWriter <;> exact id

/-! The hypothesis `hb : b.binders = []` is needed. `specTriple` applies the `∀` prefix of the block
(`underBinders`), and a `∀` over an empty range is true, so a block written `∀ u < 0 .` with no
`assumes` is satisfied. For a block with binders, the corresponding obligation is that the range is
inhabited. -/

/-! ## §5 The indexed tensor `⊗ v < e . ket` — its soundness, machine-checked

`Ket.tensorIx` is the iterated `Writer.tensor`. The two theorems below state this:

* the empty product (`e = 0`) is the identity — one branch, amplitude 1, input untouched;
* the fold composes and the binder substitutes — `⊗ j < 2 . |1⟩_q[j]` is, on the nose, the
  hand-written `|1⟩_q[0] ⊗ |1⟩_q[1]`.

Together these say the constructor introduces no new notion of state: anything it denotes was
already denotable at every concrete bound, and the only thing gained is a symbolic one. -/

private theorem toN_natCast (n : Nat) : (toI ((n : ℕ) : ℂ)).toNat = n := by simp [toI_natCast]
private theorem toN_zeroC : (toI (0 : ℂ)).toNat = 0 := by simpa using toN_natCast 0
private theorem toN_twoC : (toI (2 : ℂ)).toNat = 2 := by
  have h : ((2 : ℕ) : ℂ) = (2 : ℂ) := by norm_num
  rw [← h, toN_natCast 2]

/-- `⊗ v < 0 . k` is the identity — the empty product, not an empty state. -/
theorem tensorIx_zero_is_id (de : DefEnv) (fuel : Nat) (c : Ctx) (f : BasisFn) (k : Ket) :
    Ket.denote de fuel c (.tensorIx "j" (.lit 0) k) f = [((1 : ℂ), f)] := by
  simp [Ket.denote, SExpr.evalF, toN, toN_zeroC]

/-- `⊗ v < 2 . |1⟩_q[v]` is `|1⟩_q[0] ⊗ |1⟩_q[1]` — the fold composes and the binder binds. -/
theorem tensorIx_two_is_binary (de : DefEnv) (fuel : Nat) (f : BasisFn) :
    Ket.denote de fuel {} (.tensorIx "j" (.lit 2)
        (.w (Writer.ketConst true (Band.one Space.q (.var "j"))))) f
      = Ket.denote de fuel {} (.w (Writer.tensor
          (Writer.ketConst true (Band.one Space.q (.lit 0)))
          (Writer.ketConst true (Band.one Space.q (.lit 1))))) f := by
  simp [Ket.denote, Writer.denote, SExpr.evalF, toN, Band.wires, Ctx.withVar,
        Ctx.lookupVar, toN_zeroC, toN_twoC, List.range_succ]

end FormalRV.QParamSpec.QParamSpec.Meaning
