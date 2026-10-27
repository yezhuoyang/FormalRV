/-
  FormalRV.QParamSpec.QParamMeaning — **LAYER 6: WHAT A PARSED SPEC BLOCK *MEANS* ON THE CANONICAL RAIL.**

  ## THE GAP THIS CLOSES

  Layers 1–5 parse `QParamSpec` and make a `SpecBlock` a Lean constant.  But a `SpecBlock` is DATA:
  `assumes {{ |0⟩_q[0, n+1) }}` is a `Ket`, and a `Ket` is a list of (amplitude, basis) pairs.
  Nothing yet says what it means for THE PROGRAM to satisfy it.  Until that exists, "prove the
  parsed obligation" is not a task one can even state — which is why the demonstration so far could
  only reach `requires` (a `Prop` on its own) and stopped at the other four columns.

  ⚠⚠ **AND THE MISSING ARROW IS ONE FUNCTION, NOT A THEORY.**  `Ket.denote` already produces a
  formal superposition `List (ℂ × (Nat → Bool))`; the canonical rail already has `f_to_vec` and
  `c_eval`.  `Ket.toVec` below is the join, and `SpecBlock.sat` is the Hoare triple it enables.

  ## ★ IT LANDS ON THE ONE RAIL, DELIBERATELY

  `sat` is stated over `Circ.toBaseCom ∘ elabAt` and `c_eval` — the CORRECTNESS rail — and over
  `Circ.cost?` for the resource column, which is the RESOURCE rail.  Two concerns, one rail each,
  exactly as `HANDOFF_QPARMSPEC.md` R1 requires.  No new semantics is introduced here: every arrow
  already existed, and this file only says which composite the spec is about.

  ⚠ WHAT IS NOT DONE HERE, AND MUST NOT BE READ AS DONE.  This file STATES the obligation.  It
  proves nothing.  DJ's `ensures`/`outcomes`/`resource` are still open against it, and the existing
  legacy proof (`FormalRV/QParamSpec/DJ.lean`'s `djSpecProved`) is stated over LEAN-SIDE `dj_S`/`dj_A`/
  `dj_R_count`, not over this.  Re-binding that proof is the next step and it is a large one.
-/
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.Norm
import FormalRV.Core.UComUnitary

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open Matrix

/-! ## §1 A KET, AS A STATE ON THE CANONICAL RAIL -/

/-- ★★★ **THE JOIN.**  A parsed `Ket` denotes a formal superposition; `f_to_vec` turns each basis
    assignment into the repo's own vector.  The sum is the state.

    ⚠ The ambient assignment is `fun _ => false` — every wire `|0⟩` unless the writer says
    otherwise.  That is `assumes {{ |0⟩_q[0, n+1) }}`'s own convention and the repo's
    (`records-are-zero-based`), and making it explicit here is what stops a writer that mentions
    only SOME wires from silently inheriting junk. -/
noncomputable def Ket.toVec (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (k : Ket) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ((Ket.denote de fuel c k (fun _ => false)).map
    (fun p => p.1 • f_to_vec dim p.2)).sum

/-- An `assumes`/`ensures` assertion, as a state. -/
noncomputable def Assertion.toVec (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (a : Assertion) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  Ket.toVec de fuel c dim a.ket

/-! ## §1a ★★★★★★ THE `toVec` NORMALISATION — one lemma, and every basis writer collapses

⚠⚠ **THIS IS THE STEP THAT BLOCKS EVERY `assumes`/`ensures` IN THE CORPUS.**  `Ket.toVec` is a
`List.map` folded by `List.sum` over whatever `Ket.denote` returns, so a proof about a state has to
normalise that list before it can say anything.  Done per gadget it is a `List.map`/`List.sum`/`•`
grind each time; done ONCE it is this.

★ THE OBSERVATION: a writer whose leaves are all COMPUTATIONAL-BASIS (`ketE` / `ketConst`, and
`tensor`s of those) denotes a SINGLETON — `[(1, g)]`.  Only `ketPlus`/`ketMinus` branch, because
only they are superpositions.  So for the basis fragment the sum has one term and `toVec` is a
single `f_to_vec`, with no scalar left to match. -/

/-- Is every leaf of this writer a computational-basis ket? -/
def isBasisWriter : Writer → Bool
  | .ketE _ _     => true
  | .ketConst _ _ => true
  | .tensor l r   => isBasisWriter l && isBasisWriter r
  | .ketPlus _    => false
  | .ketMinus _   => false

/-- ★★★★★ **THE ASSIGNMENT A BASIS WRITER WRITES.**  The `∃ g` of the two lemmas below, NAMED.

⚠ An existential witness is not usable in a proof about a SPECIFIC state: to connect a parsed
`assumes` to `Gate.applyNat`'s `update f t (xor (f t) (f c))` a lane must know WHICH assignment, not
merely that one exists.  This is that assignment, and it mirrors `Writer.denote`'s basis arms
exactly — `tensor` threads left-to-right, which is the order `denote`'s `flatMap` composes in. -/
noncomputable def basisOf (de : DefEnv) (fuel : Nat) (c : Ctx) : Writer → BasisFn → BasisFn
  | .ketE e b,     f => writeBits (b.wires de fuel c) (toN (SExpr.evalF de fuel c e)) f
  | .ketConst bit b, f => (b.wires de fuel c).foldl (fun g w => setAt g w bit) f
  | .tensor l r,   f => basisOf de fuel c r (basisOf de fuel c l f)
  | .ketPlus _,    f => f
  | .ketMinus _,   f => f

/-- ★★★★★ **A BASIS WRITER DENOTES A SINGLETON.**  Induction on the writer; `tensor` multiplies the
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

/-- ★★★★★★ **…SO ITS `toVec` IS A SINGLE `f_to_vec`.**  The scalar is `1`, so nothing is left to
    normalise — this is what turns a state obligation into a statement about a BASIS ASSIGNMENT,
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

/-- ★★★★★ **THE `toVec` NORMAL FORM OF A `Σ k . α(k) · basisWriter`.** -/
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

/-- ★★★★★★ **A UNITARY CELL ON A PURE STATE STAYS PURE, AND THE VECTOR IS ALL THAT MOVES.**

`c_eval (Com.embedU U) ρ` is `U ρ Uᴴ`, so on `ρ = v vᴴ` the whole channel step collapses to `U v`.
That is what lets a gadget proof be about a BASIS ASSIGNMENT rather than about a density matrix:
combined with `toVec_of_isBasis`, a parsed `assumes` becomes `f_to_vec g`, this turns the channel
into `uc_eval U * f_to_vec g`, and the gate lemmas (`gate_cx_acts_on_basis` and its siblings) state
exactly that product.

⚠ Not specific to any gate — `U` is arbitrary, so every basis-writer gadget in the corpus crosses
this step with the same lemma instead of re-deriving the `ᴴ` bookkeeping. -/
theorem c_eval_embedU_pure {dim : Nat} (U : BaseUCom dim)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.embedU U) (v * vᴴ) = (uc_eval U * v) * (uc_eval U * v)ᴴ := by
  show uc_eval U * (v * vᴴ) * (uc_eval U)ᴴ = _
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ## §1b ★★★★ A WRITER DENOTES A **PROJECTOR** — the shape every existing proof already has

⚠⚠ **THIS IS THE DESIGN DECISION THE WHOLE REFACTOR RESTS ON, SO IT IS ARGUED AND NOT ASSERTED.**

§6 says *"a writer denotes a band-writing function, so `⊗` is composition"*.  On the density rail
the corresponding object is a PROJECTOR, and `⊗` — on DISJOINT bands, which §6 requires — is
MULTIPLICATION of commuting projectors.  That single choice buys three things:

1. **It is what the tree already proves.**  `dj_A` (A1/A2), `measAdder_A2_holds`, `grover_A` and
   Grover's `ZeroAt` are ALL of the form `P * ρ * Pᴴ = ρ`.  Re-binding them is then a change of
   NOTATION, not of content — which is the only way a refactor of this size is affordable.
2. **It respects the band.**  A ket names a band and constrains only that band; the unmentioned
   wires (DJ's record band, which carries a MIXTURE) are left free.  A global state equality is
   FALSE of DJ for exactly that reason — `specTripleTooStrong` records the refutation.
3. **It composes.**  `⊗` is `*`, so a writer built from `k` bands is a product of `k` projectors
   and a lane discharges it band by band, in any order.

⚠ THE GENERAL `Ket` — `Σ v < e . α(v) * |v⟩` — is NOT a projector and is deliberately NOT covered
here.  Grover's `ensures` is of that shape and needs a state-equality-on-a-band form.  Splitting
the two is not a gap, it is §6's own layering: `writer` and `ket` are different nonterminals. -/

/-- ★★★★ **THE ONE BAND CONSTRUCTION.**  A band names wires; a per-position 2×2 matrix says what
sits on each.  `padBand` folds them into one operator.

★★ WHY THIS AND NOT THREE FOLDS.  An earlier revision had `ketConst`/`ketE` folding
`BaseUCom.proj` through `bandProj` while `ketPlus`/`ketMinus` folded `pmProj` through a *different*
`foldl` (no `zipIdx`) written out inline — three spellings of one idea, so every property had to be
proved three times.  But `BaseUCom.proj q dim b` IS `pad_u dim q (bool_to_matrix b)` **by
definition**, and `pmProj` is a single-wire pad too (`FormalRV/QParamSpec/DJ.lean`'s `minusProj_eq_pad`).
So ONE fold over `pad_u` covers the whole `Writer` grammar, and §1c proves Hermiticity,
idempotence and cross-wire commutation ONCE for all of it. -/
noncomputable def padBand (dim : Nat) (ws : List Nat)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) : Square dim :=
  ws.zipIdx.foldl (fun P p => P * pad_u dim p.1 (M p.2)) 1

/-- The projector onto `|b⟩` across a band's wires. -/
noncomputable def bandProj (dim : Nat) (ws : List Nat) (bitAt : Nat → Bool) : Square dim :=
  ws.zipIdx.foldl (fun P p => P * BaseUCom.proj p.1 dim (bitAt p.2)) 1

/-- ★ …and it is the ONE construction, definitionally — `proj` unfolds to `pad_u`. -/
theorem bandProj_eq_padBand (dim : Nat) (ws : List Nat) (bitAt : Nat → Bool) :
    bandProj dim ws bitAt = padBand dim ws (fun j => BaseUCom.bool_to_matrix (bitAt j)) := rfl

/-- ★ `|+⟩`/`|−⟩` as projectors — `H · P_b · H`.

★★ **THIS IS DJ'S DEFINITION, ADOPTED WHOLESALE.**  `FormalRV/QParamSpec/DJ.lean:447` already defines
`minusProj q dim = uc_eval (H q) * proj q dim true * uc_eval (H q)`, and the `minus : Bool` of the
grammar lines up exactly with `proj`'s `b : Bool` — so `|−⟩` is `b = true` and `|+⟩` is `b = false`,
and `FormalRV.QParamSpec.QParamSpec.Bridge.minusProj_is_pmProj` is `rfl`.

⚠ AN EARLIER REVISION DEFINED THIS AS AN EXPLICIT `v * vᴴ` WITH A `1/√2` AMPLITUDE.  That was a
reinvention, and a costly one: DJ has a whole VERIFIED OPERATOR CALCULUS hanging off its form —
`minusProj_eq_pad` (it is a single-wire `pad_u`, so `pad_u_disjoint_comm'` applies),
`pad_comm_minusProj`, `minusProj_f_to_vec`, `minusProj_minusAt`, and `cnot_minusProj` (THE
KICKBACK, as an operator identity), all `#verify_clean`.  A `v * vᴴ` spelling reaches NONE of it.
Built from shipped objects only, as DJ's own docstring insists. -/
noncomputable def pmProj (dim q : Nat) (minus : Bool) : Square dim :=
  uc_eval (BaseUCom.H q : BaseUCom dim) * BaseUCom.proj q dim minus
    * uc_eval (BaseUCom.H q : BaseUCom dim)

/-- The 2×2 behind `|±⟩`: `H · P_b · H`.  ⚠ `rotation (π/2) 0 π` is the tree's `H`, as
    `FormalRV/QParamSpec/DJ.lean`'s `minusProj_eq_pad` uses it. -/
noncomputable def pmMat (minus : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotation (Real.pi / 2) 0 Real.pi * BaseUCom.bool_to_matrix minus
    * rotation (Real.pi / 2) 0 Real.pi

/-- ★ `pmProj` IS a single-wire pad — DJ's `minusProj_eq_pad`, generalised to both signs.  This is
    what lets `|±⟩` bands share `padBand`'s one toolbox with computational-basis bands. -/
theorem pmProj_eq_pad (dim q : Nat) (minus : Bool) :
    pmProj dim q minus = pad_u dim q (pmMat minus) := by
  show pad_u dim q _ * pad_u dim q _ * pad_u dim q _ = _
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
  rfl

/-! ### §1c THE BAND TOOLBOX — proved ONCE, for every `Writer` flavour

★ Assembled from Mathlib and FormalRV; no matrix algebra is re-proved here:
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
  simpa [padFactors] using gen ws.zipIdx 1

/-- ⚠ **`Nodup` IS LOAD-BEARING, NOT DECORATION.**  It is exactly what makes the factors sit on
    DISTINCT wires, which is `pad_u_disjoint_comm'`'s only hypothesis. -/
theorem padFactors_pairwise (dim : Nat) (ws : List Nat) (h : ws.Nodup)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) : (padFactors dim ws M).Pairwise Commute := by
  have hz : ws.zipIdx.Pairwise (fun p q => p.1 ≠ q.1) := by
    have hmap : ws.zipIdx.map Prod.fst = ws := by simp
    have hnd : (ws.zipIdx.map Prod.fst).Nodup := by rw [hmap]; exact h
    exact List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnd)
  exact List.Pairwise.map _ (fun p q hpq => pad_u_disjoint_comm' dim p.1 q.1 _ _ hpq) hz

/-- ★★★ **A PRODUCT OF STABILISERS STABILISES.**  If every factor fixes `ρ` under conjugation, so
    does their product — the inner conjugations cancel one at a time.

★ THIS IS THE LEMMA THAT LETS A LANE'S EXISTING, CLAUSE-BY-CLAUSE `A` PROOF DISCHARGE A PARSED
`ensures`.  A parsed writer denotes ONE projector (`⊗` is `*`), while a hand-written `A` column is
a CONJUNCTION of per-band stabilisations — `dj_A` is literally `(∀ i < n, proj i …) ∧ minusProj n …`.
Without this, binding a lane to its parse would mean re-proving the lane. With it, the existing
proof is carried across unchanged. -/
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

/-- ★★★ …so a BAND stabilises as soon as each of its CELLS does. -/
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

/-- ★★★ **A BAND OF HERMITIAN CELLS IS HERMITIAN.**  One theorem, every `Writer` flavour. -/
theorem padBand_conjTranspose (dim : Nat) (ws : List Nat) (h : ws.Nodup)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ j, (M j)ᴴ = M j) :
    (padBand dim ws M)ᴴ = padBand dim ws M := by
  rw [padBand_eq_prod]
  refine prod_conjTranspose _ ?_ (padFactors_pairwise dim ws h M)
  intro P hP
  simp only [padFactors, List.mem_map] at hP
  obtain ⟨p, _, rfl⟩ := hP
  rw [pad_u_conjTranspose, hM]

/-- ★★★ **A BAND OF IDEMPOTENT CELLS IS IDEMPOTENT.** -/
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

/-- ★★★ **`tr(P ρ Pᴴ) = tr(P ρ)`** — the two Born spellings coincide on any band. -/
theorem padBand_trace_sandwich (dim : Nat) (ws : List Nat) (h : ws.Nodup)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) (hH : ∀ j, (M j)ᴴ = M j) (hI : ∀ j, M j * M j = M j)
    (ρ : DensityMat dim) :
    Matrix.trace (padBand dim ws M * ρ * (padBand dim ws M)ᴴ)
      = Matrix.trace (padBand dim ws M * ρ) := by
  rw [padBand_conjTranspose dim ws h M hH, Matrix.trace_mul_cycle, padBand_idem dim ws h M hI]

-- bool_to_matrix_conjTranspose: the ONE copy is BaseUCom.bool_to_matrix_conjTranspose (Core/UComUnitary.lean §2b).

theorem bool_to_matrix_idem (b : Bool) :
    BaseUCom.bool_to_matrix b * BaseUCom.bool_to_matrix b = BaseUCom.bool_to_matrix b := by
  cases b
  · exact proj0_mul_proj0
  · exact proj1_mul_proj1

/-- ★ The `|±⟩` cell is Hermitian — `H` is, and conjugation preserves it. -/
theorem pmMat_conjTranspose (b : Bool) : (pmMat b)ᴴ = pmMat b := by
  have hH : (hMatrix)ᴴ = hMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hMatrix, Matrix.conjTranspose_apply]
  unfold pmMat
  rw [rotation_H, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH,
      FormalRV.Framework.BaseUCom.bool_to_matrix_conjTranspose, Matrix.mul_assoc]

/-- ★ …and idempotent — `H·H = 1` collapses the middle, then the cell's own idempotence. -/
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

/-- ★★★ **A `|+⟩`/`|−⟩` BAND IS A HERMITIAN IDEMPOTENT** — the same toolbox as a
    computational-basis band, because both are `padBand`s.

⚠⚠ THIS WAS NOT TRUE OF AN EARLIER `pmProj`.  When `pmProj` was an explicit rank-1 `v * vᴴ`, a
two-wire `|−⟩` band was `v_q (v_qᴴ v_q') v_q'ᴴ = ½ · v_q v_q'ᴴ` — NOT Hermitian, NOT idempotent, and
not even band-local, which silently re-created the over-strong global-state shape that §2's
`specTripleTooStrong` exists to refute.  Adopting DJ's `H · P_b · H` spelling is what makes this
theorem provable at all. -/
theorem pmBand_conjTranspose (dim : Nat) (ws : List Nat) (h : ws.Nodup) (minus : Bool) :
    (padBand dim ws (fun _ => pmMat minus))ᴴ = padBand dim ws (fun _ => pmMat minus) :=
  padBand_conjTranspose dim ws h _ (fun _ => pmMat_conjTranspose minus)

theorem pmBand_idem (dim : Nat) (ws : List Nat) (h : ws.Nodup) (minus : Bool) :
    padBand dim ws (fun _ => pmMat minus) * padBand dim ws (fun _ => pmMat minus)
      = padBand dim ws (fun _ => pmMat minus) :=
  padBand_idem dim ws h _ (fun _ => pmMat_idem minus)

/-- ★ A gate on ANOTHER wire commutes past a `|±⟩` projector — the same `pad_u_disjoint_comm'`
    that powers the band toolbox.  ⚠ `FormalRV/QParamSpec/DJ.lean`'s `pad_comm_minusProj` is now
    LITERALLY the `minus := true` instance of this (its `minusProj` is this file's `pmProj` by
    `rfl` — see `FormalRV.QParamSpec.QParamSpec.Bridge.minusProj_is_pmProj`). -/
theorem pad_comm_pmProj (dim q c : Nat) (minus : Bool) (hqc : q ≠ c)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u dim q A * pmProj dim c minus = pmProj dim c minus * pad_u dim q A := by
  rw [pmProj_eq_pad]
  exact pad_u_disjoint_comm' dim q c _ _ hqc

/-- ★★★ **THE ONE DENOTATION OF A WRITER ON THE DENSITY RAIL.**  `⊗` is `*`. -/
noncomputable def Writer.proj (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    Writer → Square dim
  | .ketConst b band => bandProj dim (band.wires de fuel c) (fun _ => b)
  | .ketE e band     =>
      bandProj dim (band.wires de fuel c) (fun j => Nat.testBit (toN (SExpr.evalF de fuel c e)) j)
  | .ketPlus band    => padBand dim (band.wires de fuel c) (fun _ => pmMat false)
  | .ketMinus band   => padBand dim (band.wires de fuel c) (fun _ => pmMat true)
  | .tensor l r      => Writer.proj de fuel c dim l * Writer.proj de fuel c dim r

/-! ### §1d ★★★★ CONSOLIDATION PINS — the claims of this refactor, MACHINE-CHECKED

Prose about "one construction" is worth nothing.  These theorems go RED if it stops being true.
`scripts/checks/check_one_semantics.py` is the companion guard: it catches a SECOND definition appearing
tomorrow, which a theorem about today's definitions cannot. -/

/-- ★ EVERY writer atom's projector IS a `padBand`.  Four arms, four `rfl`s. -/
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

/-- ★ …and `⊗` is multiplication, so a whole writer is a PRODUCT of `padBand`s. -/
theorem writer_tensor_is_mul (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (l r : Writer) :
    Writer.proj de fuel c dim (.tensor l r)
      = Writer.proj de fuel c dim l * Writer.proj de fuel c dim r := rfl

/-- ★★★ **ONE TOOLBOX REACHES EVERY ARM.**  Hermiticity of a `|0⟩`/`|e⟩` band and of a `|±⟩`
    band are the SAME theorem at different cells — which is the entire point of `padBand`. -/
theorem writer_atom_conjTranspose (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (band : Band)
    (h : (band.wires de fuel c).Nodup) :
    ((Writer.proj de fuel c dim (.ketMinus band))ᴴ = Writer.proj de fuel c dim (.ketMinus band))
    ∧ (∀ e : SExpr, (Writer.proj de fuel c dim (.ketE e band))ᴴ
          = Writer.proj de fuel c dim (.ketE e band)) := by
  constructor
  · rw [writer_ketMinus_is_padBand]; exact pmBand_conjTranspose dim _ h true
  · intro e
    rw [writer_ketE_is_padBand]
    exact padBand_conjTranspose dim _ h _ (fun j => FormalRV.Framework.BaseUCom.bool_to_matrix_conjTranspose _)

/-! ### §1e ★★★★★ THE CHANNEL PRESERVES HERMITICITY — **THE MISSING HALF OF EVERY `ensures`**

⚠⚠ **THIS IS THE LEMMA THAT TURNS WHAT THE LANES PROVE INTO WHAT THE PARSE DEMANDS, AND IT DID NOT
EXIST ANYWHERE IN THE TREE.**

The lanes prove ONE-SIDED support statements — `Grover.ZeroAt dim q ρ` is literally
`proj q dim false * ρ = ρ`, and `Lookup`/`MeasAdder` have the same shape.  `satisfiesWriter` below
demands a CONJUGATION, `P * ρ * Pᴴ = ρ`.  Getting from one to the other needs `ρ * P = ρ`, i.e.
`ρᴴ = ρ` — and `DensityMat` is `abbrev DensityMat := Square dim`, with the physical constraints
DELIBERATELY not in the type (`FormalRV/Core/DensitySem.lean:29`).  So Hermiticity is not free; it
has to be propagated through the channel, and nothing did.

★ IT IS FOUR CASES, BECAUSE `BaseCom` HAS FOUR CONSTRUCTORS.  `cskip` is the identity; `embedU`
conjugates; `useq` composes; `meas` conjugates by each projector and ADDS.  Every one preserves
`ρᴴ = ρ`, which is the standard fact that a Kraus channel maps Hermitian to Hermitian — stated here
because a lane cannot cite prose.

⚠ HOME.  This belongs in `FormalRV/Core/DensitySem.lean` beside `c_eval`, and is here only because
that file sits under the whole tree and moving it costs a full rebuild.  It is general — it
mentions nothing of the spec language — so move it down when the core is next touched. -/

/-- ★★★★★ **`c_eval` MAPS HERMITIAN TO HERMITIAN.** -/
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

/-- ★★★ **A PRODUCT OF ONE-SIDED SUPPORTS IS A ONE-SIDED SUPPORT.**  The `outcomes` companion of
`prod_stabilises`: an `outcomes` read is `trace (P * ρ)`, so what a lane needs there is `P * ρ = ρ`
and NOT the conjugation.  Both directions are needed because the two columns ask different
questions of the same band. -/
theorem prod_support {dim : Nat} (ρ : DensityMat dim) :
    ∀ (L : List (Square dim)), (∀ M ∈ L, M * ρ = ρ) → L.prod * ρ = ρ
  | [], _ => by simp
  | x :: t, h => by
      have hx : x * ρ = ρ := h x (by simp)
      have ht : t.prod * ρ = ρ := prod_support ρ t (fun M hM => h M (by simp [hM]))
      rw [List.prod_cons, Matrix.mul_assoc, ht, hx]

/-- ★★★ …so a BAND supports as soon as each of its CELLS does. -/
theorem padBand_support (dim : Nat) (ws : List Nat) (M : Nat → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : DensityMat dim) (h : ∀ p ∈ ws.zipIdx, pad_u dim p.1 (M p.2) * ρ = ρ) :
    padBand dim ws M * ρ = ρ := by
  rw [padBand_eq_prod]
  refine prod_support ρ _ ?_
  intro P hP
  simp only [padFactors, List.mem_map] at hP
  obtain ⟨p, hp, rfl⟩ := hP
  exact h p hp

/-- ★★★ …and the state every lane starts from IS Hermitian, so the hypothesis is dischargeable
    rather than decorative.  `pureOf dim f` is `v * vᴴ`, and `(v * vᴴ)ᴴ = v * vᴴ`. -/
theorem pureOf_conjTranspose (dim : Nat) (f : BasisFn) :
    (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)ᴴ
      = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f := by
  show (f_to_vec dim f * (f_to_vec dim f)ᴴ)ᴴ = f_to_vec dim f * (f_to_vec dim f)ᴴ
  simp [Matrix.conjTranspose_mul]

/-- ★★★★★ **ONE-SIDED SUPPORT ⟹ THE PARSE'S CONJUGATION.**  This is the arrow every lane's `A`
column needs and none of them could state: `P * ρ = ρ` with `P` Hermitian and `ρ` Hermitian gives
`P * ρ * Pᴴ = ρ`.

★ Note it needs NO idempotence and no positivity — just the two Hermiticity facts. -/
theorem stabilises_of_support {dim : Nat} (P : Square dim) (ρ : DensityMat dim)
    (hP : Pᴴ = P) (hρ : ρᴴ = ρ) (h : P * ρ = ρ) : P * ρ * Pᴴ = ρ := by
  have hright : ρ * P = ρ := by
    have h2 := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul, hρ, hP] at h2
  rw [hP, h, hright]

/-- ★★★★ **THE `ensures` FORM OF A PER-WIRE ZERO CLAIM.**  A band whose every cell one-sidedly
supports `ρ` STABILISES `ρ` — which is exactly `satisfiesWriter` for a `|0⟩`/`|e⟩` writer.

★ NOTE WHAT IS *NOT* NEEDED: no `Nodup`, no idempotence, no positivity.  `padBand_stabilises`
already reduces the band to its cells, and each cell needs only the two Hermiticity facts — so this
is cheaper to apply than the per-wire route a lane would otherwise reach for. -/
theorem padBand_stabilises_of_support (dim : Nat) (ws : List Nat)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ j, (M j)ᴴ = M j)
    (ρ : DensityMat dim) (hρ : ρᴴ = ρ)
    (hcell : ∀ p ∈ ws.zipIdx, pad_u dim p.1 (M p.2) * ρ = ρ) :
    padBand dim ws M * ρ * (padBand dim ws M)ᴴ = ρ := by
  refine padBand_stabilises dim ws M ρ (fun p hp => ?_)
  exact stabilises_of_support _ ρ (by rw [pad_u_conjTranspose, hM]) hρ (hcell p hp)

/-- ★★ **WRITING `false` ACROSS A BAND OF AN ALL-`false` ASSIGNMENT CHANGES NOTHING.**
    Induction on the band.  ⚠ NOT `rfl`: `setAt g w false` is `fun k => if k == w then false else g k`,
    which is EXTENSIONALLY the all-false function and not definitionally it. -/
theorem foldl_setAt_false : ∀ (ws : List Nat) (f : BasisFn), (∀ i, f i = false) →
    ∀ i, (ws.foldl (fun g w => setAt g w false) f) i = false
  | [],     _, hf, i => hf i
  | w :: t, f, hf, i =>
      foldl_setAt_false t (setAt f w false)
        (fun j => by show (if j == w then false else f j) = false
                     split <;> simp [hf]) i

/-- ★★★★ **AN `assumes {{ |0⟩_q[…] }}` IS THE ALL-ZEROS PURE STATE.**

⚠⚠ **THIS STEP IS NOT `rfl`, AND ASSUMING IT WAS IS WHAT KEPT THE `A` COLUMN HONEST-BUT-OPEN.**
Every lane's per-wire release facts are proved at `pureOf dim (fun _ => false)`, while `specTriple`
feeds `Assertion.toVec` of the parsed `assumes` writer.  They ARE the same state — `Ket.toVec`'s
ambient assignment is `fun _ => false` and a `ketConst false` writer only writes `false` over it —
but `Ket.denote` returns a LIST folded with `•`/`List.sum`, and the written assignment is
`fun k => if k == w then false else …`, so the equality needs `funext`, `one_smul` and
`List.sum_singleton`, not reduction. -/
theorem toVec_ketConst_false (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (band : Band) :
    Ket.toVec de fuel c dim (.w (.ketConst false band)) = f_to_vec dim (fun _ => false) := by
  have h : (band.wires de fuel c).foldl (fun g w => setAt g w false) (fun _ => false)
      = (fun _ => false) :=
    funext (fun i => foldl_setAt_false _ _ (fun _ => rfl) i)
  show (List.map (fun p => p.1 • f_to_vec dim p.2)
    [((1 : ℂ), (band.wires de fuel c).foldl (fun g w => setAt g w false) (fun _ => false))]).sum = _
  rw [h]
  simp

/-- ★ A pure state `v * vᴴ` is Hermitian — so `pureOf` is, and it is the `hρ` every lane needs. -/
theorem outer_conjTranspose {dim : Nat} (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (v * vᴴ)ᴴ = v * vᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- ★★★★ **`{{ w }}` MEANS: the state is STABILISED by `w`'s projector.**
    This is `dj_A`'s shape, `measAdder_A2`'s shape and `grover_A`'s shape, verbatim. -/
noncomputable def satisfiesWriter (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (w : Writer) (ρ : DensityMat dim) : Prop :=
  let P := Writer.proj de fuel c dim w
  P * ρ * Pᴴ = ρ

/-- ★★★★★★ **ONE-SIDED SUPPORT ⟹ `satisfiesWriter`, FOR *EVERY* WRITER.**

⚠⚠ **THE TREE HAD THIS ARROW ONLY FOR `ketConst`** (`satisfiesWriter_ketConst_of_support` below),
i.e. only for computational-basis bands.  A `|+⟩`/`|−⟩` band — which is what every PHASE gadget's
frame spec names, DJ's `ensures {{ |−⟩_q[n] }}` among them — had no route from the one-sided fact a
lane proves to the two-sided form `satisfiesWriter` demands.  That missing arrow, not the physics,
is what blocked the `|±⟩` half of the semantic column.

★ **AND THE WRITER'S SHAPE IS IRRELEVANT TO THE ARGUMENT**, which is why this supersedes the
per-arm version rather than sitting beside it: `P σ Pᴴ = σ` follows from `P σ = σ` and `σᴴ = σ` by
transposing the first hypothesis, for ANY `P` whatsoever.  Taking `ᴴ` of `P σ = σ` gives
`σᴴ Pᴴ = σᴴ`, i.e. `σ Pᴴ = σ` under `hσ`; then `P σ Pᴴ = P σ = σ`.

⇒ A lane owes exactly TWO facts for any `ensures {{ w }}`: the one-sided support, and Hermiticity of
the state (`outer_conjTranspose` supplies the latter for any pure state). -/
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

/-- ★★★★★★ **THE ARROW: per-wire one-sided support ⟹ `satisfiesWriter`.**

⚠⚠ **THIS COMPOSITION WAS THE ACTUAL GAP, AND A DOCSTRING CLAIMED IT WAS ALREADY CLOSED.**
`c_eval_conjTranspose` and `padBand_stabilises_of_support` both existed, and `GroverParsed`'s `A`
bullet read "✅ … `padBand_stabilises_of_support` consume[s] it".  It did not: that lemma takes
`ρᴴ = ρ` as a HYPOTHESIS, and nothing in the tree discharged it from `c_eval_conjTranspose`.
`padBand_stabilises_of_support` had **zero consumers outside this file** — green and dead.  An
adversarial audit found it; the compiler could not, because a lemma nobody calls is still correct.

★ WHAT A LANE NOW OWES for an `ensures {{ |b⟩_q[lo,hi) }}` column is exactly ONE fact per wire —
`proj q dim b * c_eval C ρ = c_eval C ρ`, i.e. the ONE-SIDED `ZeroAt` its `kz`/`ez` calculus already
produces — plus Hermiticity of the INPUT, which `outer_conjTranspose` supplies for any pure state.
The conjugation form, the band product and the `ᴴ` bookkeeping are discharged here, once, for every
lane. -/
theorem satisfiesWriter_ketConst_of_support (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (band : Band) (b : Bool) (C : BaseCom dim) (ρ : DensityMat dim) (hρ : ρᴴ = ρ)
    (hcell : ∀ q ∈ band.wires de fuel c,
      BaseUCom.proj q dim b * c_eval C ρ = c_eval C ρ) :
    satisfiesWriter de fuel c dim (.ketConst b band) (c_eval C ρ) := by
  show Writer.proj de fuel c dim (.ketConst b band) * c_eval C ρ
      * (Writer.proj de fuel c dim (.ketConst b band))ᴴ = c_eval C ρ
  rw [writer_ketConst_is_padBand]
  refine padBand_stabilises_of_support dim _ _ (fun _ => FormalRV.Framework.BaseUCom.bool_to_matrix_conjTranspose b) _
    (c_eval_conjTranspose C ρ hρ) (fun p hp => ?_)
  have hmap : (band.wires de fuel c).zipIdx.map Prod.fst = band.wires de fuel c := by simp
  exact hcell p.1 (by rw [← hmap]; exact List.mem_map_of_mem hp)

/-- ★★★★★★ **THE SAME ARROW FOR A *VALUE* BAND** — `ensures {{ |u⟩_q[lo,hi) }}`.

⚠⚠ **`satisfiesWriter_ketConst_of_support` CANNOT SERVE HERE AND THE DIFFERENCE IS NOT COSMETIC.**
Its per-wire obligation is at ONE bit `b`, the same for every wire of the band.  A `ketE` band asks
for `Nat.testBit V i` at wire `i` — a bit that VARIES along the band and, at a symbolic `V`, is
never known to be either.  That is why `GE2021.prog`'s `readout` (`assumes |u⟩`, `ensures |u⟩`)
had no route to `satisfiesWriter` at all.

★ THE ARGUMENT IS UNCHANGED — `padBand_stabilises_of_support` is already stated at an ARBITRARY
`M : Nat → Matrix`, and `bool_to_matrix` is Hermitian at every bit.  So this is the `ketConst`
proof with `fun _ => b` replaced by `fun j => Nat.testBit V j`, and nothing else moves.

⇒ A LANE OWES exactly one fact per wire — `proj q dim (Nat.testBit V i) * σ = σ` at the wire's own
INDEX `i` in the band — plus Hermiticity of the input. -/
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

/-! ## §1c ★★★★★★ THE SUBSYSTEM PROJECTOR — what a GENERAL ket means on the wires it names

⚠⚠ **THIS EXISTS BECAUSE `specTriple`'s `| none =>` ARM IS FALSE OF EVERY MEASURING BLOCK.**  That
arm is a FULL `dim`-wide density equality and `Assertion.toVec` pads every UNNAMED wire with `|0⟩`,
so a block that measures — leaving a MIXTURE on its record band — cannot satisfy it.
`specTripleTooStrong` below already records this in terms, with DJ as the evidence, and states the
intent: *"A KET NAMES A BAND, AND A KET ASSERTION CONSTRAINS ONLY THAT BAND."*  ⚠ The fix it points
at, `specTripleStabilises`, was never written.

★ **CONFIRMED NUMERICALLY, NOT ARGUED** (2026-08-24).  `primer`'s `gadgetPaper`, simulated as a
density matrix exactly as `toBaseCom` lowers it: at `n = 1,2,3` with real and complex `α` the DATA
marginal matches the target EXACTLY, while the record wire comes back maximally mixed
(`diag = [0.5, 0.5]`).  A control reading `Rz(d+i,0)` as the identity instead of `Z` breaks the
data marginal too — so the block's kickback cancellation is load-bearing, the CIRCUIT is right, and
it is the OBLIGATION that is wrong.

★ **THE CONSTRUCTION, AND WHY IT NEEDS NO PARTIAL-TRACE THEORY.**  `Assertion.toVec` yields
`v = ψ ⊗ |0…0⟩` on (named, unnamed).  Flipping the unnamed wires by a mask `k` sends `v` to
`ψ ⊗ |k⟩`, and those are orthonormal across `k`, so

    Pψ ⊗ I  =  Σ_k  X_k |v⟩⟨v| X_k          (k over assignments to the unnamed wires)

which is built entirely from `padBand`.  ⚠ A naive RANK-ONE projector would NOT do: it cannot
stabilise a mixture.  It is specifically the `⊗ I` on the unnamed wires that makes the record
band harmless, which is the same thing `Writer.proj` already achieves for a bare writer — and why
the `some w` arm has always worked for measuring blocks like `mz`. -/

/-- the wires of `[0,dim)` an assertion does NOT name. -/
noncomputable def restWires (dim : Nat) (ws : List Nat) : List Nat :=
  (List.range dim).filter (fun w => decide (w ∉ ws))

/-- two wire lists with the same MEMBERS leave the same rest-set. -/
theorem restWires_congr {dim : Nat} {ws ws' : List Nat} (h : ∀ w, w ∈ ws ↔ w ∈ ws') :
    restWires dim ws = restWires dim ws' := by
  unfold restWires
  apply List.filter_congr
  intro w _
  simp only [h w]

/-! ### §1c′ FORGETTING THE UNNAMED WIRES — the machinery the `| none =>` arm actually needs.

★★★★★★ **THIS IS THE FIX `specTripleTooStrong`'s DOCSTRING HAS NAMED FOR MONTHS.**  It pointed at a
`specTripleStabilises` "below" that did not exist; `grep` found no such definition anywhere in the
tree.  The corrected notion is built here and the `| none =>` arm of `specTriple` now uses it.

★ **NO PARTIAL-TRACE THEORY ENTERS THE TREE.**  "Forget a wire" is written as `Com.meas w X cskip`
— measure, and flip on the `1` outcome — which is exactly `Tr_w(ρ) ⊗ |0⟩⟨0|` re-prepared at `|0⟩`,
and is already in the measurement semantics.  So the whole construction is four `Com`s deep and
needs no new import, no matrix helper, and no reordering of this file.

⚠ **WHY THIS LIVES HERE AND NOT IN `Corpus/Primer/StabArm.lean`.**  StabArm is DOWNSTREAM of
`Rail.lean`, and Rail contains two `| none =>`-arm producers that must be repaired IN PLACE.  The
earlier bridge route (`specTripleStabilises_of_specTriple`, which takes the OLD `specTriple` as a
hypothesis) cannot survive the flip: after it there is no old `specTriple` to bridge FROM. -/

/-- reset ONE wire, out of the measurement semantics that is already there. -/
noncomputable def resetAt (dim w : Nat) : BaseCom dim :=
  Com.meas w (Com.embedU (BaseUCom.X w)) Com.cskip

/-- reset a LIST of wires, left to right. -/
noncomputable def resetChain (dim : Nat) : List Nat → BaseCom dim
  | []     => Com.cskip
  | w :: t => Com.useq (resetAt dim w) (resetChain dim t)

/-- ★★★★★ **FORGET A SET OF WIRES.**  `Tr_rs(ρ) ⊗ |0…0⟩⟨0…0|`, written as a `BaseCom`. -/
noncomputable def forgetRest (dim : Nat) (rs : List Nat) (ρ : DensityMat dim) : DensityMat dim :=
  c_eval (resetChain dim rs) ρ

theorem forgetRest_nil (dim : Nat) (ρ : DensityMat dim) : forgetRest dim [] ρ = ρ := rfl

theorem forgetRest_cons (dim w : Nat) (t : List Nat) (ρ : DensityMat dim) :
    forgetRest dim (w :: t) ρ = forgetRest dim t (c_eval (resetAt dim w) ρ) := rfl

/-- ★★★★ **THE RESET CELL, AS TWO KRAUS PADS.** -/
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

/-- ★★★★★ **THE RESET CELL IS BLIND TO AN `X` ON ITS OWN WIRE.** -/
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

/-- ★★★★★ **A WIRE ALREADY AT `|0⟩` IS UNTOUCHED BY ITS RESET.** -/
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

/-- ★★★★★ **A STATE ALREADY `|0⟩` ON EVERY FORGOTTEN WIRE IS A FIXED POINT.** -/
theorem forgetRest_of_support (dim : Nat) :
    ∀ (rs : List Nat) (ρ : DensityMat dim), ρᴴ = ρ →
      (∀ w ∈ rs, BaseUCom.proj w dim false * ρ = ρ) → forgetRest dim rs ρ = ρ
  | [],     _, _,  _ => rfl
  | w :: t, ρ, hρ, h => by
      rw [forgetRest_cons, resetAt_of_support dim w ρ hρ (h w (by simp))]
      exact forgetRest_of_support dim t ρ hρ (fun u hu => h u (by simp [hu]))

/-- ★★★★★★ **`{{ ket }}` MEANS: equal AFTER FORGETTING the wires the `ensures` never names.**

    This is the shape §6 always described — "a ket names a band, and a ket assertion constrains only
    that band" — and the shape `dj_A`, MeasAdder's `A2` and Grover's `A` are all already written in.
    ⚠ It is strictly WEAKER than the density equality it replaces (see `satisfiesKetStab_of_eq`), so
    flipping the arm cannot make any already-proved row false. -/
noncomputable def satisfiesKetStab (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (ρ : DensityMat dim) : Prop :=
  let rs := restWires dim (Ket.wires de fuel c kt)
  forgetRest dim rs ρ
    = forgetRest dim rs (Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ)

/-- ★ when the `ensures` names EVERY wire the arm IS the old density equality — so nothing is lost
    on a block whose assertion is genuinely total. -/
theorem satisfiesKetStab_eq_full (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (ρ : DensityMat dim) (h : restWires dim (Ket.wires de fuel c kt) = []) :
    satisfiesKetStab de fuel c dim kt ρ
      ↔ ρ = Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ := by
  show forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt)) _ ↔ _
  rw [h]
  exact Iff.rfl

/-- ★★★★★ **THE CONGRUENCE EVERY OLD `none`-ARM PRODUCER CITES.**  A proof that produced the OLD
    arm's density equality produces the new arm by `congrArg` — one `refine` line per producer.
    This is the whole of the repair to `Rail.lean`, and the reason the flip is a WEAKENING. -/
theorem satisfiesKetStab_of_eq (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (ρ : DensityMat dim)
    (h : ρ = Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ) :
    satisfiesKetStab de fuel c dim kt ρ :=
  congrArg _ h

/-- the X-mask flipping exactly the rest-wires selected by the bits of `k`. -/
noncomputable def xMask (dim : Nat) (rs : List Nat) (k : Nat) : Square dim :=
  padBand dim rs (fun j => if Nat.testBit k j then σx else 1)

/-- ★★★★ **THE SUBSYSTEM OPERATOR OF A GENERAL KET** — rank-one on the wires it names, free
elsewhere.

⚠⚠⚠ **IT IS A PROJECTOR ONLY FOR A NORMALISED KET, AND THE CORPUS'S KETS ARE NOT NORMALISED.
DO NOT BUILD THE `none` ARM ON THIS YET.**  Measured numerically: with `‖v‖ = 1` it is idempotent
(`|P² − P| ≈ 1e-16`) and fixes `v vᴴ`; with `‖v‖ = 3.71` it is NOT (`|P² − P| ≈ 1.5e+02`, and
`P ρ = ρ` fails by 23).  A `∀α` block quantifies over an ARBITRARY `g : ℕ → ℂ` — `gadgetPaper`'s
does — so its `toVec` has no normalisation, and `α = 0` is a legal instantiation which no
rescaling repairs.

⇒ **THE SCALE-FREE NOTION IS THE PARTIAL TRACE**, which is what the numerical test actually
confirmed: `gadgetPaper`'s output and its target agree after tracing out the record band, at every
`α`.  My earlier claim that this construction avoids partial-trace theory was WRONG; it avoids it
only in the normalised case, which is not the case the corpus needs.

★ KEPT, NOT DELETED, because `satisfiesKet_of_support` below is true of ANY `P` and will carry
over unchanged once `P` is the right operator — and because the next reader deserves the measured
reason this route was abandoned rather than a third rediscovery. -/
noncomputable def ketProj (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (kt : Ket) :
    Square dim :=
  let v  := Ket.toVec de fuel c dim kt
  let rs := restWires dim (Ket.wires de fuel c kt)
  ∑ k ∈ Finset.range (2 ^ rs.length), xMask dim rs k * (v * vᴴ) * xMask dim rs k

/-- ★★★★★ **`{{ ket }}` MEANS: the state is STABILISED by the ket's projector** — the shape
`satisfiesWriter` already has for a bare writer, lifted to a general ket.  ⚠ NOT an equality;
`specTripleTooStrong` records why equality is false of DJ and the numerical test why it is false
of `gadgetPaper`. -/
noncomputable def satisfiesKet (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (ρ : DensityMat dim) : Prop :=
  let P := ketProj de fuel c dim kt
  P * ρ * Pᴴ = ρ

/-- ★★★★★★ **ONE-SIDED SUPPORT ⟹ `satisfiesKet`.**  The SAME argument as
`satisfiesWriter_of_support`, and it carries for the same reason that one records: the projector's
SHAPE is irrelevant — `P σ Pᴴ = σ` follows from `P σ = σ` and `σᴴ = σ` for ANY `P` whatsoever. -/
theorem satisfiesKet_of_support (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (σ : DensityMat dim) (hσ : σᴴ = σ)
    (hone : ketProj de fuel c dim kt * σ = σ) :
    satisfiesKet de fuel c dim kt σ := by
  show ketProj de fuel c dim kt * σ * (ketProj de fuel c dim kt)ᴴ = σ
  have hright : σ * (ketProj de fuel c dim kt)ᴴ = σ := by
    have := congrArg Matrix.conjTranspose hone
    rwa [Matrix.conjTranspose_mul, hσ] at this
  rw [Matrix.mul_assoc, hright, hone]

/-- An assertion whose ket IS a bare writer — the common case, and the only one with a
    projector meaning.  `none` when the ket is a genuine superposition. -/
def Assertion.asWriter (a : Assertion) : Option Writer :=
  match a.ket with
  | .w x => some x
  | _    => none

/-! ## §2 THE FIVE COLUMNS, AS ONE OBLIGATION -/

/-- ⚠⚠⚠ **THIS EQUALITY IS TOO STRONG, AND DJ's EXISTING PROOF IS THE EVIDENCE.  DO NOT BUILD ON
    IT — see `specTripleStabilises` below for the shape that is actually owed.**

    `FormalRV/QParamSpec/DJ.lean:499`'s `dj_A` — already PROVED — states the same content as
    `ensures {{ |0⟩_q[0,n) ⊗ |−⟩_q[n] }}` like this:

    ```
    (∀ i < n, proj i dim false * ρ_out * (proj i dim false)ᴴ = ρ_out)     -- A1: inputs at |0⟩
    ∧ minusProj n dim * ρ_out * (minusProj n dim)ᴴ = ρ_out                -- A2: target at |−⟩
    ```

    — PROJECTOR STABILISATION on the wires the assertion NAMES, not a global density equality.
    And that is not a stylistic difference: `ρ_out` also lives on the RECORD band
    `[rec+n, rec+2n)`, which the `ensures` does not mention and which carries a MIXTURE over
    measurement outcomes.  So `c_eval C ⟦assumes⟧ = ⟦ensures⟧` is FALSE of DJ — the right-hand side
    is a pure state on `[0,n]` and the left-hand side is not pure at all.

    ★ **A KET NAMES A BAND, AND A KET ASSERTION CONSTRAINS ONLY THAT BAND.**  §6's whole point is
    that a writer writes a band; the meaning of `{{ w }}` must therefore be "the state is
    stabilised by the projector onto `w` on `w`'s wires", which is exactly the shape `dj_A`,
    MeasAdder's `A2` and Grover's `A` are all already written in.  That is why the owner's
    "the proof should be mostly the same" is right — but only against the stabilisation form. -/
noncomputable def specTripleTooStrong (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  match b.assumes, b.ensures with
  | some pre, some post =>
      c_eval C (Assertion.toVec de fuel c dim pre * (Assertion.toVec de fuel c dim pre)ᴴ)
        = Assertion.toVec de fuel c dim post * (Assertion.toVec de fuel c dim post)ᴴ
  | _, _ => True

/-- ★★★★★ **THE `S`/`A` COLUMN — `assumes` ⟹ `ensures`, AS BAND STABILISATION.**

    Read: run the channel on the state the `assumes` writer prepares, and the result is STABILISED
    by the `ensures` writer's projector.  ⚠ Not equal to it — see `specTripleTooStrong` for why
    equality is false of DJ, and §1b for why stabilisation is the shape that scales.

    ⚠⚠ **AN OMITTED `ensures` IS `False`, NOT `True`.**  §7 lets a line be omitted, but a spec
    that promises nothing must not READ as satisfied: `triple_is_vacuous_without_assumes` was the
    compiled proof that the `True` default silently made every shipped lane pass.  The default is
    inverted here, so a missing `ensures` FAILS loudly and the lane must append the line.
    ⚠⚠ **THIS LINE USED TO SAY that a `ket` which is not a bare writer "also lands in the `False`
    branch".  IT IS FALSE OF THE CODE BELOW and has been since the `none` arm was written.**  A
    non-writer `ket` lands in the STATE-EQUALITY arm (`| none =>`), which is a real obligation, not
    a refusal.  Corrected 2026-08-22 after a corpus survey read this docstring and reported all
    thirteen phase/Σ rows as "unprovable by construction" — they are not; they are unproved.
    ★ The stale-docstring-as-blocker pattern has now cost this tree three separate false verdicts
    (`e81a87eb` Shor's cost, `bbf37297` Grover ×3).  READ THE CODE. -/
noncomputable def specTriple (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  -- ⚠⚠ **THE BLOCK'S `∀` PREFIX IS PART OF THE CLAIM, AND IT WAS BEING IGNORED.**
  --   `SpecBlock.binders` carries the `∀ u < e .` / `∀α .` prefix a block opens with, and
  --   `SpecBlock.pre` has always applied it to the `requires` column via `underBinders`.  This
  --   column did not: it read the assertions in the CALLER's `Ctx`, where `u` is unbound — and
  --   an unbound name evaluates to `0`, so `spec probe: ∀ u < 2 . ∀ v < 2 . …` MEANT only its
  --   `u = v = 0` instance.  60 of the design corpus's 75 blocks open with a binder.
  --   Same vacuity class as an unresolved `define`.
  -- ★ TRANSPARENT FOR EVERY EXISTING CONSUMER: `underBinders … [] c k` IS `k c` definitionally,
  --   and every shipped block (DJ, Grover, MeasAdder, Shor) has `binders := []`.
  underBinders de fuel b.binders c (fun c =>
  match b.assumes, b.ensures with
  | some pre, some post =>
      let ρin := Assertion.toVec de fuel c dim pre * (Assertion.toVec de fuel c dim pre)ᴴ
      match Assertion.asWriter post with
      -- ★ a bare WRITER names a BAND, so it constrains that band and nothing else.
      | some w => satisfiesWriter de fuel c dim w (c_eval C ρin)
      -- ★ a general KET names a BAND too, so it constrains that band AFTER FORGETTING the rest.
      -- ⚠⚠ **THIS LINE USED TO BE A FULL `dim`-WIDE DENSITY EQUALITY, AND THAT WAS WRONG.**
      --   `Assertion.toVec` pads every wire the assertion does NOT name with `|0⟩` — including the
      --   RECORD band — so for any block that MEASURES the equality is false: the record wires end
      --   in a MIXTURE.  Measured on `gadgetPaper` (2026-08-24): the DATA marginal matches the
      --   target exactly at `n = 1,2,3`, real and complex `α`, while the record wire comes back
      --   `diag = [0.5, 0.5]`.  `StabArm.gp_strict_arm_is_false` is the COMPILED refutation, at
      --   every `n`, on every non-zero input.  The circuits were right; the obligation was not.
      -- ★ THE OLD SHAPE IS NOT LOST — it is kept, under its honest name, as
      --   `specTripleTooStrong` above, whose docstring has carried "DO NOT BUILD ON IT" and named
      --   this replacement for months.
      -- ★ THE CHANGE IS A WEAKENING (`satisfiesKetStab_of_eq`), so no already-proved row becomes
      --   false; the eleven proved rows that sat on this arm re-route by one `refine` line each.
      | none   => satisfiesKetStab de fuel c dim post.ket (c_eval C ρin)
  | _, _ => False)

/-- The `R` column: the parsed `resource` keys against the walk that prices the ground circuit.
    ⚠ Only the five `Cost` keys are checked here; `depth`/`width`/`ops`/`qubits`/`toffdepth` live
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

/-! ★ `specSat` — THE WHOLE OBLIGATION — now lives AFTER `specOutcomes` (§3), because it reads
the `outcomes` column and that column's checker is defined there.  Moved 2026-08-29 with the
`outcomes` conjunct; see its docstring for the compiled counterexample that forced it. -/

/-! ## §3 ★★★★★ `outcomes` — THE BORN READ-OFF, AND IT IS THE MAJORITY CASE

⚠⚠ **THREE OF THE FIVE LANES' `S` COLUMNS ARE `outcomes`, NOT `ensures`.**  Measured, not assumed:

| lane | its Lean `S` says | which QParamSpec line that IS |
|---|---|---|
| DJ | `probAllRecordsZero … = if a = 0 then 1 else 0` | `outcomes Pr[c[0,n) = a] = 1` |
| Grover | `readsProb dim (rec+n) n s … = groverProb n k` | `outcomes Pr[c[0,n) = s] = groverProb(n,k)` |
| Shor | `κ / (log N)^4 ≤ shorSuccessProb …` | `outcomes Pr[…] ≥ …` — a BOUND, hence `CmpOp` |
| MeasAdder | `c_eval C (pureOf f) = bandMix …` | `ensures` — a state equality over a MIXTURE |
| Lookup | `c_eval C (pureVec …) = ∑ r . … • pureVec …` | `ensures` — superposition AND mixture |

⇒ the `A` columns are the STABILISATION half (§1b) and the `S` columns split two–three between
`ensures` and `outcomes`.  Anyone re-binding a lane must check WHICH, because the two have
different meanings and different proofs.

⚠ **AND THE READ-OFF ITSELF IS ALREADY DUPLICATED IN THE TREE** — `FormalRV.Examples.Grover.Spec.readsProb` is
`trace (recProj dim rec n s * ρ)` while `FormalRV.Examples.DJ.Spec.probAllRecordsZero` is
`(trace (recProj dim rec n * ρ * (recProj dim rec n)ᴴ)).re`, over two DIFFERENT `recProj`s.  They
agree (a projector satisfies `tr (PρPᴴ) = tr (Pρ)`), but nothing says so.  The core defines ONE
below; both lanes owe a `rfl`-or-one-lemma alias to it. -/

/-- ★★★ **THE ONE BORN READ-OFF.**  `Pr[ band = v ]`, LSB-first, reusing `bandProj` — so the
    projector a `ket` denotes and the projector a `Pr[…]` measures are THE SAME OBJECT. -/
noncomputable def bandReadsProb (dim : Nat) (ws : List Nat) (v : Nat) (ρ : DensityMat dim) : ℂ :=
  Matrix.trace (bandProj dim ws (fun j => Nat.testBit v j) * ρ)

/-- ★★★★★ **A SUPPORTED BAND READS ITS OWN TRACE** — so `Pr[ … ] = 1` on a unit-trace state.

⚠ THIS IS THE `outcomes` COMPANION OF `padBand_stabilises`, AND THE DIFFERENCE MATTERS.  A Born
read is `trace (P * ρ)`, so what it needs is the ONE-SIDED `P * ρ = ρ`; an `ensures` needs the
CONJUGATION `P * ρ * Pᴴ = ρ`.  The tree had the second (`prod_stabilises`) and nothing for the
first, which is why `outcomes` columns looked harder than they are: with `prod_support` above, a
`Pr[…] = 1` line is this rewrite plus the lane's own trace fact. -/
theorem bandReadsProb_of_support (dim : Nat) (ws : List Nat) (v : Nat) (ρ : DensityMat dim)
    (h : bandProj dim ws (fun j => Nat.testBit v j) * ρ = ρ) :
    bandReadsProb dim ws v ρ = Matrix.trace ρ := by
  unfold bandReadsProb
  rw [h]

/-- ★★★★★ **THE PROJECTOR A KET *DENOTES* IS THE PROJECTOR A `Pr[…]` *MEASURES*.**

This is the single most load-bearing consolidation claim in the whole layer, and it is the one a
reader is most entitled to disbelieve, because the two arrive by completely different routes:
`Writer.proj` comes from §6's WRITER grammar, `bandReadsProb` from §7's `outcomes` line.  If they
were merely "compatible", every lane would owe a translation lemma and the tree would grow a
second Born rail.  They are the SAME TERM. -/
theorem born_reads_exactly_what_the_ket_denotes (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (v : Nat) (band : Band) (ρ : DensityMat dim) :
    bandReadsProb dim (band.wires de fuel c) v ρ
      = Matrix.trace (Writer.proj de fuel c dim (.ketE (.lit v) band) * ρ) := by
  simp [bandReadsProb, Writer.proj, bandProj, toN, toI, SExpr.evalF]

/-- ★★★ **THE RECORD SLOTS A `Pr[ P ]` LINE SAMPLES — THE MAXIMUM BAND *EXTENT*.**

⚠⚠⚠ **THIS WAS THE MAXIMUM BAND *WIDTH* (`hi - lo`) UNTIL 2026-09-04, AND THAT MADE EVERY OFFSET
BAND READ `0`.**  The window `eventProb` samples is `[recBase, recBase + w)` and the predicate is
evaluated at `regs := Nat.testBit v ·`, so a band written `c[lo, hi)` reads BIT `lo + st*j` of `v`
(`SExpr.evalF`'s `.bandRead` arm uses `lo` RAW, with no `recBase` shift).  With `w = hi - lo`, a
band whose base reached its own width addressed bits `v` does not have: `v < 2 ^ w` forces them all
`false`, the predicate rejected EVERY reading, and `eventProb` was identically `0` — which is what
`Audit/CainXu2026/Semantic/OutcomesChain.lean` and `Audit/Gidney2025/Semantic/OutcomesChain.lean`
measured when they refuted two shipped `outcomes` rows FOR EVERY LOWERING.

★ THE FIX IS THE EXTENT: `w` = max over the predicate's own `c`-bands of `hi`.  Then every slot any
band NAMES is inside the window (`eventWidth_covers_every_slot_a_nonempty_band_names`), and — the
other half of the same statement — the window's wire at position `lo + j` is exactly the wire
`Band.wires` gives that band in the SISTER arm `Outcomes.prCmp`
(`eventProb_window_contains_the_prCmp_wires`).  The two arms of `outcomes` now read one register.

⚠ IT IS A NO-OP AT `lo = 0`: see `eventProb_is_unchanged_when_every_band_starts_at_zero`, which is
why `Shor.prog`'s proved row (`c[0, m)`) is untouched. -/
noncomputable def eventWidth (de : DefEnv) (fuel : Nat) (c : Ctx) (pr : SProp') : Nat :=
  (pr.cBands.map (fun b => toN (SExpr.evalF de fuel c b.2))).foldl Nat.max 0

/-- ⚠⚠ **THE OLD, DEFECTIVE READING — A NAMED CONTROL, AND NOTHING ELSE READS IT.**  Kept so the
no-op theorem below can be STATED (old = new wherever every band starts at `0`) and so the
disagreement off `0` can be exhibited rather than described. -/
noncomputable def eventWidthByMaxBandWidth (de : DefEnv) (fuel : Nat) (c : Ctx)
    (pr : SProp') : Nat :=
  (pr.cBands.map (fun b =>
    toN (SExpr.evalF de fuel c b.2) - toN (SExpr.evalF de fuel c b.1))).foldl Nat.max 0

/-- ★★★ **THE FILTERED BORN SUM OVER A WINDOW OF `w` RECORD SLOTS.**

⚠ THE WINDOW IS `recBase + 0 … recBase + w - 1` — CONTIGUOUS, and NOT "only the slots the bands
actually name".  Two independent reasons, either one fatal to the compacted alternative:

* **the bit↔slot correspondence would be silently relabelled.**  `bandProj` pairs POSITION `j` of
  the wire list with BIT `j` of `v`, while the predicate reads bit `lo + st*j` — an ABSOLUTE slot
  index.  Only the contiguous list makes position `k` mean slot `k`; a compacted list would
  renumber every band base by however many unnamed slots lie below it.
* **the sum would stop being a probability.**  Over a contiguous window of `w` wires the
  projectors `{ bandProj ws (testBit v ·) }_{v < 2^w}` are pairwise orthogonal and sum to `1`, so
  the unfiltered sum is `trace ρ` and the filtered one lies in `[0, trace ρ]`.  With `|ws| = L < w`
  and `v` still ranging over `2 ^ w`, each projector would be visited `2 ^ (w - L)` times and the
  "probability" could exceed `1`.

A slot inside the window that no band names is simply MARGINALISED over — it is summed on both
branches of the `if`, which is the correct treatment of a record slot the event does not mention. -/
noncomputable def eventProbAtWidth (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ : DensityMat dim) (pr : SProp') (w : Nat) : ℂ :=
  open Classical in
  ((List.range (2 ^ w)).map (fun v =>
    if SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr
    then bandReadsProb dim ((List.range w).map (fun j => c.recBase + j)) v ρ else 0)).sum

/-- ★★★ **THE CHARACTERISTIC PROJECTOR OF AN EVENT, AS A PROBABILITY.**

`Pr[ P ]` sums the band's Born weight over every reading `v` that satisfies `P`.  The predicate is
evaluated with the register set to `v` — which is what `Ctx.regs` and `SExpr.bandRead` exist for,
so `c[0,m)` inside `P` reads the value being summed over.

⚠ THE BAND IS THE WHOLE CLASSICAL REGISTER `[0, rw)`.  A predicate may mention several `c` bands
(Shor's mentions `c[0,m)`), and taking the union is the only choice that does not depend on which
band the author wrote first — `eventWidth` is that union's EXTENT. -/
noncomputable def eventProb (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ : DensityMat dim) (pr : SProp') : ℂ :=
  eventProbAtWidth de fuel c dim ρ pr (eventWidth de fuel c pr)

/-! ### §3a ★★★★★ THE WINDOW REALLY DOES COVER WHAT THE PREDICATE READS -/

/-- every band's EXTENT is at most the window width. -/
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

/-- ★★★★★ **EVERY SLOT A NONEMPTY BAND NAMES IS INSIDE THE WINDOW.**  This is the whole content of
the 2026-09-04 repair: under the old `hi - lo` reading a band based at `lo ≥ hi - lo` named slots
the window did not contain, and the predicate read `false` at every one of them. -/
theorem eventWidth_covers_every_slot_a_nonempty_band_names (de : DefEnv) (fuel : Nat) (c : Ctx)
    (pr : SProp') (b : SExpr × SExpr) (hb : b ∈ pr.cBands)
    (hne : toN (SExpr.evalF de fuel c b.1) < toN (SExpr.evalF de fuel c b.2)) :
    toN (SExpr.evalF de fuel c b.1) < eventWidth de fuel c pr :=
  Nat.lt_of_lt_of_le hne (le_eventWidth_of_mem de fuel c pr b hb)

/-- ★★★★★★ **THE TWO ARMS OF `outcomes` NOW READ ONE REGISTER.**  `Outcomes.prCmp` measures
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

/-- ★★★★ **A WINDOW NO READING SATISFIES CARRIES NO MASS** — for EVERY state, so this says nothing
about any circuit.  It is the one lemma both paper refutations were built on; it lives here now
rather than twice downstream. -/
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
  exact if_neg (hno v (List.mem_range.mp hv))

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

/-! ### §3a-anti ★★★★★★★★ THE ANTI-VACUITY LINE — A GOOD READING EXISTS INSIDE THE WINDOW

`eventWidth_covers_every_slot_a_nonempty_band_names` says the window REACHES a nonempty band's
base.  On its own that only kills the refutations; it does not say the Born sum ever accepts
anything.  ⚠ A repaired reader under which every event still had probability `0` would be exactly
as useless as the old one, and the `≥ 1/8` rows would still be unprovable — so the repair is only
worth the name if some reading in the window satisfies the predicate.  These three say one does.

★ THE WITNESS IS THE BAND'S OWN BASE BIT, and it is the reading the OLD window could never hold:
under `hi - lo` the window stopped at or below `lo`, so `2 ^ lo` was out of range by construction. -/

/-- ★★★★★ **THE POSITIVE TWIN OF A BAND READING `0`, WITH ITS VALUE** — set the base bit and the
band reads at least `1`, at ANY stride.  Bit `j` of the read sits at `lo + stride*j`, so `j = 0` is
the base bit whatever the stride is, and it alone contributes `2^0 = 1`.

★ The VALUE is what the two corollaries need: `SProp'.holds` compares through `toI`, and `x ≠ 0`
in `ℂ` does NOT give `toI x ≠ 0` (a value in `(0,1)` floors to `0`).  Exposing the `Nat` once is
what keeps the two forms from being two proofs. -/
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
    rw [if_neg (by simp; omega)]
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

/-- …and nonzero THROUGH `toI`, which is the form `SProp'.cmp CmpOp.ne … (SExpr.lit 0)` compares. -/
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

/-- ★★★★★★★★ **THE WINDOW CONTAINS A READING THAT SATISFIES A NONEMPTY BAND'S `≠ 0` CONJUNCT.**

Both halves come from the repair: `2 ^ lo < 2 ^ eventWidth` is `eventWidth_covers_…` exponentiated,
and the band reads `1` there.  ⚠ Under the OLD width this conjunction was CONTRADICTORY whenever
`lo ≥ hi - lo` — which is what made the Cain–Xu and Gidney rows refutable. -/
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

/-! ### §3b ★★★★★★ THE NO-OP: OFFSET `0` IS EXACTLY WHERE THE OLD READING WAS RIGHT -/

/-- ★★★★★ **OLD WIDTH = NEW WIDTH WHENEVER EVERY BAND STARTS AT `0`.** -/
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

/-- ★★★★★★ **THE NO-OP, AT THE PROBABILITY.**  The repaired `eventProb` IS the old `eventProb` —
term for term, at every state and every predicate — whenever every band of the predicate starts at
`0`.  `Shor.prog:161` writes `c[0, m)`, so `Audit/Vanilla/ChainOutcomes.lean`'s proved
`outcomes` row reads exactly the number it read before. -/
theorem eventProb_is_unchanged_when_every_band_starts_at_zero (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (ρ : DensityMat dim) (pr : SProp')
    (hlo : ∀ b ∈ pr.cBands, toN (SExpr.evalF de fuel c b.1) = 0) :
    eventProbAtWidth de fuel c dim ρ pr (eventWidthByMaxBandWidth de fuel c pr)
      = eventProb de fuel c dim ρ pr := by
  rw [eventWidthByMaxBandWidth_eq_eventWidth_of_zero_bases de fuel c pr hlo]
  rfl

/-! ### §3c ⚠ THE CONTROL — THE TWO READINGS REALLY DO DISAGREE OFF `0` -/

/-- an `outcomes` predicate in exactly the shape the three paper rows write: a `≠ 0` conjunct on a
`c`-band based at a NONZERO offset.  `c[5, 8)` — three slots, based at slot `5`. -/
def offsetBandPred : SProp' :=
  SProp'.cmp CmpOp.ne
    (SExpr.bandRead Space.c (SExpr.lit 5) (SExpr.lit 8) (SExpr.lit 1)) (SExpr.lit 0)

theorem offsetBandPred_cBands :
    offsetBandPred.cBands = [(SExpr.lit 5, SExpr.lit 8)] := by
  simp [offsetBandPred, SProp'.cBands, SExpr.cBands]

/-- ★★★ **THE OLD READING SAMPLED THREE SLOTS; THE REPAIRED ONE SAMPLES EIGHT** — and the band the
predicate names lives in slots `5,6,7`, i.e. ENTIRELY OUTSIDE the old window.  A control must
discriminate; this one exhibits a predicate at which the two readings are different numbers. -/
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

/-- ★★★★ **AND THE OLD WINDOW MISSED EVERY SLOT SUCH A BAND NAMES.**  Generic: a band whose base
reaches the OLD window width names no slot the old sum could see, whatever the state — which is
why `eventProb` was `0` at the two paper rows.  Compare
`eventWidth_covers_every_slot_a_nonempty_band_names`, which is the repaired statement. -/
theorem the_old_window_missed_the_slots_an_offset_band_names (de : DefEnv) (fuel : Nat) (c : Ctx)
    (pr : SProp') (b : SExpr × SExpr)
    (hoff : eventWidthByMaxBandWidth de fuel c pr ≤ toN (SExpr.evalF de fuel c b.1)) :
    ∀ j : Nat, ¬ (toN (SExpr.evalF de fuel c b.1) + j
      < eventWidthByMaxBandWidth de fuel c pr) := by
  intro j; omega

noncomputable def outcomesHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ : DensityMat dim) : Outcomes → Prop
  | .none => True
  -- ⚠ `relR`, NOT `rel`: a probability compared through `toI` is compared through `⌊·⌋`, and every
  -- probability below `1` floors to `0`.  See `outcomes_floored_was_vacuous` below.
  | .prCmp band val op bound =>
      CmpOp.relR op
        (bandReadsProb dim (band.wires de fuel c) (toN (SExpr.evalF de fuel c val)) ρ).re
        (SExpr.evalF de fuel c bound).re
  -- ★★ `Pr[ P ]` for an EVENT — Shor's `Pr[ rFound(c[0,m), m, r, a, N) ] ≥ …`.  `P` is not a band
  -- read; it is a PREDICATE ON THE READING.  Its characteristic projector is the sum of the
  -- band projectors at every value the predicate accepts, so the probability is that sum's Born
  -- weight.  ⚠ `Classical.propDecidable`: `SProp'.holds` is `Prop`-valued and the sum must branch
  -- on it.  Noncomputable, like everything on this rail.
  | .prPred pr op bound =>
      CmpOp.relR op (eventProb de fuel c dim ρ pr).re (SExpr.evalF de fuel c bound).re
  | .and l r => outcomesHolds de fuel c dim ρ l ∧ outcomesHolds de fuel c dim ρ r

/-- ⚠⚠★★★ **THE CONTROL FOR A VACUITY I SHIPPED AND THEN CAUGHT.**

An earlier `outcomesHolds` compared `toI (bandReadsProb …)` with `toI (…)`.  This theorem is the
proof that the reading was worthless: at a probability of `1/2` against a bound of `0`, the FLOORED
comparison SUCCEEDS (`⌊½⌋ = 0 = ⌊0⌋`) and the REAL one FAILS.  Grover's `outcomes` line is exactly
of that shape — `Pr[c[0,n) = s] = groverProb(n,k)` with `groverProb` strictly between `0` and `1` —
so under the old reading Grover's headline claim was `0 = 0`: true of a program that never touches
the record band.

★ A CONTROL MUST DISCRIMINATE.  This one exhibits ONE value at which the two readings DISAGREE,
which is the only thing that shows the fix changed something. -/
theorem outcomes_floored_was_vacuous :
    CmpOp.rel .eq (toI ((1 : ℂ)/2)) (toI ((0 : ℂ))) ∧ ¬ CmpOp.relR .eq ((1 : ℝ)/2) 0 := by
  constructor
  · show toI ((1 : ℂ)/2) = toI ((0 : ℂ))
    norm_num [toI]
  · intro h
    norm_num at h

/-- The `outcomes` column of a block.  ⚠ `CmpOp` is carried, not assumed `=`: Shor's line is `≥`,
    and a meaning that hard-coded equality would be unprovable for it. -/
noncomputable def specOutcomes (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (ρ : DensityMat dim) : Prop :=
  outcomesHolds de fuel c dim ρ b.outcomes

/-- ★★★★★ **THE `outcomes` COLUMN, AT A CHANNEL** — `specOutcomes` takes an output density
    matrix; this runs the block's own `assumes` through `C` to produce one, under the block's `∀`
    prefix (the same binder discipline `specTriple` uses).

    ⚠ A block with an `outcomes` line but NO `assumes` has no input state to read it against, so
    it is ill-formed; that is the `| none` arm.  A block with no `outcomes` line is vacuously fine
    — `outcomesHolds .none = True`. -/
noncomputable def specOutcomesOf (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c (fun c' =>
    -- ★★★★★★ **THE BLOCK'S OWN `requires` GUARDS THIS COLUMN (2026-08-31).**
    -- ⚠⚠ WITHOUT IT THIS COLUMN WAS FALSE, NOT MERELY WEAK.  `underBinders` re-quantifies the
    --   block's `∀ r < N` here, INDEPENDENTLY of the one `SpecBlock.pre` applies — and `pre`'s
    --   consequent never mentions `r`, so it says nothing about any particular `r`.  The obligation
    --   was therefore "for EVERY j < N, Pr[ ofPost(…) = j ] ≥ 4e⁻²/(π²(log₂N)⁴)", and `ofPost`
    --   returns `0` or a genuine order, so at any unattained `j` the probability is exactly `0`
    --   against a strictly positive bound.  `outcomes_needs_its_requires_guard` is the control.
    -- ★ `.guard` is the requires' ANTECEDENT, not the requires: see `SProp'.guard`'s docstring for
    --   why the whole implication has no teeth here.  A block whose `requires` is not an
    --   implication guards on `tt`, so no already-stated row changes shape.
    SProp'.holds de fuel c' b.requires.guard →
    match b.assumes with
    | some pre =>
        specOutcomes b de fuel c' dim
          (c_eval C (Assertion.toVec de fuel c' dim pre
            * (Assertion.toVec de fuel c' dim pre)ᴴ))
    | none => b.outcomes = Outcomes.none)

/-! ### ★★★★★★ THE CLASSICAL COLUMN — `c[lo, hi) = e`, AND WHY IT IS ITS OWN COLUMN

⚠⚠ **A RECORD IS NOT A QUANTUM STATE.**  Until 2026-08-31 the only way a column could say what the
classical register holds was to write it as a ket (`|v⟩_c[…]`).  That denotes the right object — a
projector onto the computational-basis subspace where those wires read `v` — but the notation
signals a superposition that a classical register cannot be in, and it puts a classical fact inside
the quantum assertion.  `Assertion.creg` is the separate, EQUATIONAL column; this is its meaning.

★ Its content is a SUPPORT statement, which is exactly what a Born read consumes
(`bandReadsProb_of_support`) — so a block that states its record in `ensures` owes nothing extra
for the deterministic half of its `outcomes` column. -/

/-- one classical clause: the band's projector at the clause's value fixes the state. -/
noncomputable def cregHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (rho : DensityMat dim) (cs : List (Band × SExpr)) : Prop :=
  ∀ p ∈ cs, bandProj dim ((p.1).wires de fuel c)
      (fun j => Nat.testBit (toN (SExpr.evalF de fuel c p.2)) j) * rho = rho

/-- ★★★★★★ **THE `ensures`' CLASSICAL COLUMN, AT A CHANNEL.**  Same binder discipline as
`specTriple` and `specOutcomesOf`.  ⚠ A block that names no record has `creg = []` and this is
vacuously true — which is why adding it disturbs nothing already proved. -/
noncomputable def specCregOf (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c (fun c' =>
    match b.assumes, b.ensures with
    | some pre, some post =>
        cregHolds de fuel c' dim
          (c_eval C (Assertion.toVec de fuel c' dim pre
            * (Assertion.toVec de fuel c' dim pre)ᴴ)) post.creg
    | _, _ => True)

/-- ★★★ **THE CONTEXT A BLOCK'S COLUMNS ARE EVALUATED AT.**  Its `vars`, and its RECORD BASE fed
    from the unit's own declared `q:` width — which is what `Ctx.rbase` is FOR ("It is now a FIELD,
    fed from the `q:` expression of the unit's own declaration line, which `SpecBlock.qWidth`
    parses"), and what `FormalRV.Examples.DJ.Parsed.djCtx` already does.

    ⚠⚠ **`specSat` USED TO BUILD A BARE `{ vars := … }` AND NEVER SET THIS**, so every `c`-space
    band it read was offset by `0` instead of by the declared width.  `Ctx.rbase`'s own docstring
    names the consequence for the first lane that has records: DJ's `c[0,n)` then denotes the
    PADDING band, not the records.  Nothing caught it because `specSat` had ZERO USES repo-wide —
    the columns were proved at `djCtx` (which sets it) and never welded to `specSat` (which did
    not).  Counterexample: `Audit.SpecSatWeld.c_band_wires_move_with_the_record_base`. -/
noncomputable def blockCtx (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (dim : Nat) (env : VarEnv) : Ctx :=
  { vars := ("dim", ((dim : Nat) : ℂ)) :: env.map (fun p => (p.1, ((p.2 : Nat) : ℂ))),
    rbase := match b.qWidth with
      | some w => toN (SExpr.evalF de fuel
          { vars := ("dim", ((dim : Nat) : ℂ)) :: env.map (fun p => (p.1, ((p.2 : Nat) : ℂ))) } w)
      | none   => 0 }

/-! ★★★ **`specSat` LIVES DOWNSTREAM NOW** — `FormalRV/QParamSpec/ProgramSatisfiesItsSpec.lean`.

⚠⚠ IT WAS HERE, AND THAT PLACEMENT IS *WHY* TWO WHOLE COLUMNS WENT UNENFORCED.  A meaning file
cannot conjoin a checker it cannot see: `specLayeringOK` (which prices `depth`/`toffdepth`) and
`resourceIsFullyMeant` (which FORBIDS writing a key nothing checks) both live in `QParamLayering`,
which imports THIS file.  So `specSat` could not mention them — and 321 written `.prog` lines bound
nothing as the direct consequence.

★ THE RULE THIS ENCODES: **the whole obligation must sit downstream of EVERY column checker**, so
that adding a column can never be silently optional.  `blockCtx` stays here, because the columns
themselves evaluate at it. -/


/-! ## §V ANTI-VACUITY -/

/-- ⚠⚠ **THE DEFAULT IS NOW `False`, AND THIS IS THE COMPILED PROOF OF IT.**  The previous version
    of this theorem said the opposite — that a missing `assumes` made the triple `True` — and it
    was correct of the definition at the time.  That default meant every shipped `requires`-only
    lane "satisfied" its spec while promising nothing, which is the vacuity class this file exists
    to prevent.  Inverted in place so the record of the fix survives. -/
theorem triple_fails_without_assumes
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hb : b.binders = []) (h : b.assumes = none) : ¬ specTriple b de fuel c dim C := by
  unfold specTriple
  rw [hb, h]
  cases b.ensures.bind Assertion.asWriter <;> exact id

/-! ⚠⚠ **WHY `hb : b.binders = []` HAD TO BE ADDED, STATED RATHER THAN HIDDEN.**

`specTriple` now applies the block’s `∀` prefix (`underBinders`), which is what makes a corpus
block like `spec probe: ∀ u < 2 . ∀ v < 2 . …` mean its universal claim instead of only its
`u = v = 0` instance.  But a `∀` over an EMPTY range is vacuously true, so a block written
`∀ u < 0 .` with no `assumes` is now SATISFIED — correct ∀-semantics, and a genuine weakening of
the guarantee this control used to give unconditionally.

⇒ The control still holds exactly where the suite lives: every shipped block (DJ, Grover,
MeasAdder, Shor) has `binders = []`, so nothing regressed.  For a BINDER-BEARING block the
anti-vacuity obligation is different in kind — it is the range being inhabited — and that belongs
with the non-vacuity column (`N_false_at`), not here.  Recorded so the next reader does not
mistake the narrowed hypothesis for an oversight. -/


/-! ## §5 ★★★ THE INDEXED TENSOR `⊗ v < e . ket` — ITS SOUNDNESS, MACHINE-CHECKED

⚠⚠ **A NEW KET CONSTRUCTOR IS A NEW WAY TO BE WRONG, so its meaning is pinned here rather than
argued in a docstring.**  `Ket.tensorIx` claims to be the ITERATED `Writer.tensor` — nothing more.
The two theorems below are that claim, and they go RED if the denotation ever drifts:

* the EMPTY product (`e = 0`) is the identity — one branch, amplitude 1, input untouched;
* the fold COMPOSES and the binder SUBSTITUTES — `⊗ j < 2 . |1⟩_q[j]` is, on the nose, the
  hand-written `|1⟩_q[0] ⊗ |1⟩_q[1]`.

Together these say the constructor introduces no new notion of state: anything it denotes was
already denotable at every CONCRETE bound, and the only thing gained is a SYMBOLIC one. -/

private theorem toN_natCast (n : Nat) : (toI ((n : ℕ) : ℂ)).toNat = n := by simp [toI_natCast]
private theorem toN_zeroC : (toI (0 : ℂ)).toNat = 0 := by simpa using toN_natCast 0
private theorem toN_twoC : (toI (2 : ℂ)).toNat = 2 := by
  have h : ((2 : ℕ) : ℂ) = (2 : ℂ) := by norm_num
  rw [← h, toN_natCast 2]

/-- ★ `⊗ v < 0 . k` IS THE IDENTITY — the empty product, not an empty state. -/
theorem tensorIx_zero_is_id (de : DefEnv) (fuel : Nat) (c : Ctx) (f : BasisFn) (k : Ket) :
    Ket.denote de fuel c (.tensorIx "j" (.lit 0) k) f = [((1 : ℂ), f)] := by
  simp [Ket.denote, SExpr.evalF, toN, toN_zeroC]

/-- ★★ `⊗ v < 2 . |1⟩_q[v]` IS `|1⟩_q[0] ⊗ |1⟩_q[1]` — the fold composes AND the binder binds. -/
theorem tensorIx_two_is_binary (de : DefEnv) (fuel : Nat) (f : BasisFn) :
    Ket.denote de fuel {} (.tensorIx "j" (.lit 2)
        (.w (Writer.ketConst true (Band.one Space.q (.var "j"))))) f
      = Ket.denote de fuel {} (.w (Writer.tensor
          (Writer.ketConst true (Band.one Space.q (.lit 0)))
          (Writer.ketConst true (Band.one Space.q (.lit 1))))) f := by
  simp [Ket.denote, Writer.denote, SExpr.evalF, toN, Band.wires, Ctx.withVar,
        Ctx.lookupVar, toN_zeroC, toN_twoC, toN_natCast, List.range_succ]

end FormalRV.QParamSpec.QParamSpec.Meaning

-- reparse-2026-08-29
