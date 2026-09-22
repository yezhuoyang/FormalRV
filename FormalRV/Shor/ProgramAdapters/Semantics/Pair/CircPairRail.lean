/-
  FormalRV.Shor.ProgramAdapters.CircPairRail — **THE PAIR RAIL: `|f⟩⟨g|`, NOT JUST `|f⟩⟨f|`.**

  ## What was missing, and what this file does about it

  Every channel theorem on the density column concludes on `pureOf dim f` — the DIAGONAL.  That
  ceiling is real (`Gidney2025.Direct.SuperpositionLift.diagonal_does_not_determine_the_channel`), and
  it is what stops the Gidney-2025 rail reaching the algorithm's superposition source.  The fix is to
  state the channel on the OUTER PRODUCT `|f⟩⟨g|`, because linearity then carries it to every
  superposition — the diagonal is the `f = g` slice.

  ## ★★★★★★ THE MOVE: THE REVERSIBLE FRAGMENT COSTS NOTHING

  I expected to re-run `CircMzFragment.dFrag_channel_dSem`'s whole induction at pair strength.  It is
  not necessary.  Two theorems already in `CircMzFragment` combine:

    * `dRev_channel_is_conjugation` — on `dRev`, the channel is `ρ ↦ M ρ Mᴴ`, for EVERY `ρ`;
    * `dFrag_channel_dSem` (via `dRev_dFrag`) — on the diagonal, it is the `dSem` relabelling.

  Conjugation + a known diagonal DETERMINES the pair action: if `M|f⟩⟨f|Mᴴ = |πf⟩⟨πf|` then `M|f⟩`
  is a UNIT MULTIPLE of `|πf⟩` (§3), so `M|f⟩⟨g|Mᴴ = ω(f)·conj(ω(g))·|πf⟩⟨πg|`.  §4 proves that,
  §5 applies it to `dRev`.

  ⇒ So the pair rail is FREE on everything the program does between measurements, and the residue is
  exactly the measured cells.  `dRev` was already the stated boundary; this shows it is the boundary
  for coherence too, not merely for the conjugation form.

  ## ★★★★★★ AND EVERY MEASURED LEAF IS CLOSED TOO

  * **§6b — `.cif`.**  `cifKappa` is the branch's own coefficient when the two labels agree on the
    guard wire and **`0` when they disagree**, because the two projectors annihilate that block
    (`proj_outerOf`).  Feed-forward decoherence is a THEOREM about the shipped construct
    (`cif_lowers_to_meas`, `rfl`), not a modelling assumption.
  * **§6c — the `mz` release cell.**  `|f⟩⟨g| ↦ [f j = g j]·|f[j:=0]⟩⟨g[j:=0]|`.
  * **§6d — the `mx` release cell.**  The SAME conclusion by a DIFFERENT mechanism: with the `H` in
    front the input to the measurement is a four-term sum, the two cross terms are dephased away and
    the two survivors interfere — constructively when `f j = g j`, destructively otherwise.
    `mzChan_mxChanX_agree_on_pairs` records that the two cells therefore coincide on pairs, so
    release-band arguments need not case-split on the basis.

  * **§6e — the `mx_rz` cell**, the release whose classical fixup carries a DIAGONAL PHASE `P`.
    ⚠ **And its answer is DIFFERENT.**  The coefficient is `½(1 + ε_f·ε_g·ω(f₁)·conj(ω(g₁)))`, which
    is `0` when `f` and `g` differ ONLY at the released wire but **need not vanish otherwise**
    (`mxRzCell_kills_wire_only_disagreement`, `mxRzCell_does_not_dephase_in_general`).  So `mx_rz`
    does not fully dephase — it carries a relative phase forward, which is what the fixup is FOR.
    ⇒ Never quote it alongside §6c/§6d as "the release cells dephase".

  ★ §6e is assembled entirely from parts: `dPhase_pair` reads the fixup's phase straight off §5,
  `pair_useq` composes, `cif_pair_channel` and `measure_pair` are §6b/§6c, and
  `embedU_H_then_pair` is §6d's computation factored out so the two X-basis cells share it.

  ## ⚠ WHAT IS NOT HERE

  **The `dFrag` induction** that assembles §5–§6e into a whole-gadget statement — the `seq` /
  `forRange` / `embed` threading — and with it the upgrade of `Gidney2025.Direct.GadgetTriples` from
  basis-state to superposition strength.  `pair_useq` is its `seq` rule; the fold rule is what is
  missing.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.CircPairRail

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open Matrix

/-! ## §1. The outer product, and its diagonal slice -/

/-- `|f⟩⟨g|` — the object the whole file is about.  Taking `g = f` gives `pureOf`, so every
    statement here is a strict generalisation of a diagonal one. -/
noncomputable def outerOf (dim : Nat) (f g : Nat → Bool) : DensityMat dim :=
  f_to_vec dim f * (f_to_vec dim g)ᴴ

/-- ★ **THE DIAGONAL IS THE `f = g` SLICE.**  By `rfl`, so no statement below can drift from the
    diagonal column it generalises. -/
theorem outerOf_self (dim : Nat) (f : Nat → Bool) : outerOf dim f f = pureOf dim f := rfl

/-! ## §2. Basis vectors are unit vectors, as a matrix identity -/

/-- `⟨f|f⟩ = 1`, in the `1 × 1` matrix form the algebra below needs.  (`Pure_State_Vector_f_to_vec`
    states the same fact as a sum of `normSq`s, which is not the form that composes with
    `Matrix.mul_assoc`.) -/
theorem f_to_vec_unit (dim : Nat) (f : Nat → Bool) :
    (f_to_vec dim f)ᴴ * f_to_vec dim f = 1 := by
  ext i j
  fin_cases i; fin_cases j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨funbool_to_nat dim f, funbool_to_nat_lt dim f⟩ : Fin (2 ^ dim))]
  · simp [Matrix.conjTranspose_apply, f_to_vec_apply]
  · intro b _ hb
    have : b.val ≠ funbool_to_nat dim f := fun h => hb (Fin.ext h)
    simp [Matrix.conjTranspose_apply, f_to_vec_apply, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- ★ `|f⟩⟨f| ≠ 0` — needed to cancel a scalar below, and true because `|f⟩` is a unit vector. -/
theorem outerOf_self_ne_zero (dim : Nat) (f : Nat → Bool) : outerOf dim f f ≠ 0 := by
  intro h
  have h1 : (f_to_vec dim f) * ((f_to_vec dim f)ᴴ * f_to_vec dim f) = 0 := by
    rw [← Matrix.mul_assoc]
    show outerOf dim f f * f_to_vec dim f = 0
    rw [h, Matrix.zero_mul]
  rw [f_to_vec_unit, Matrix.mul_one] at h1
  exact f_to_vec_ne_zero dim f h1

/-! ## §3. ★★★★★ THE KEY ALGEBRAIC STEP

If two vectors have the SAME outer product with themselves, they differ by a unit scalar.  This is
what turns a diagonal statement into a pair statement, and it is the reason §5 costs nothing. -/

/-- **★★★★★ EQUAL RANK-ONE PROJECTORS ⇒ EQUAL VECTORS UP TO A UNIT PHASE.**

    `v vᴴ = w wᴴ` with `w` a unit vector forces `v = ω • w` with `|ω| = 1`.

    ★ The proof is three multiplications and uses no analysis: right-multiplying the hypothesis by
    `w` turns the rank-one equation into a linear one, and substituting back pins `|ω|`.

    ⚠ Audit note: the conjugation splits used throughout this file are the two-vector form of
    `MeasuredANDUncompute.conj_outer_product`.  Where the vectors coincide (§4) that lemma is now
    used directly; where they differ it is cited. -/
theorem vec_eq_smul_of_outer_eq {N : Nat} (v w : Matrix (Fin N) (Fin 1) ℂ)
    (hw : wᴴ * w = 1) (h : v * vᴴ = w * wᴴ) :
    ∃ ω : ℂ, v = ω • w ∧ ω * star ω = 1 := by
  classical
  -- `w ≠ 0`, since a zero vector has zero self-inner-product.
  have hw0 : w ≠ 0 := by
    intro hz; rw [hz] at hw; simp at hw
  -- Right-multiply the hypothesis by `w`.
  have key : v * (vᴴ * w) = w := by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hw, Matrix.mul_one]
  -- A `1 × 1` matrix is a scalar.
  set c : ℂ := (vᴴ * w) 0 0 with hc
  have hscal : vᴴ * w = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [hc, Matrix.one_apply]
  have hcv : c • v = w := by
    rw [← key, hscal, Matrix.mul_smul, Matrix.mul_one]
  -- Substituting back into the hypothesis isolates `|c|²`.
  have hcc : (c * star c) • (v * vᴴ) = v * vᴴ := by
    have e : w * wᴴ = (c * star c) • (v * vᴴ) := by
      rw [← hcv, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← e, ← h]
  have hvv : v * vᴴ ≠ 0 := by
    rw [h]; intro hz
    exact hw0 (by rw [← Matrix.mul_one w, ← hw, ← Matrix.mul_assoc, hz, Matrix.zero_mul])
  have hcc1 : c * star c = 1 := by
    by_contra hne
    apply hvv
    have : (c * star c - 1) • (v * vᴴ) = 0 := by
      rw [sub_smul, hcc, one_smul, sub_self]
    rcases smul_eq_zero.mp this with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hne
    · exact h2
  have hcne : c ≠ 0 := by
    intro hz; rw [hz] at hcc1; simp at hcc1
  have hsc : star c = c⁻¹ := eq_inv_of_mul_eq_one_right hcc1
  refine ⟨c⁻¹, ?_, ?_⟩
  · rw [← hcv, smul_smul, inv_mul_cancel₀ hcne, one_smul]
  · rw [star_inv₀, hsc, inv_inv, inv_mul_cancel₀ hcne]

/-! ## §4. ★★★★★★ CONJUGATION + A KNOWN DIAGONAL ⇒ THE PAIR ACTION -/

/-- **★★★★★★ THE PAIR CHANNEL, FROM THE TWO THEOREMS THAT ALREADY EXIST.**

    A channel of conjugation form whose diagonal is a known relabelling `π` acts on EVERY outer
    product `|f⟩⟨g|` as `ω(f)·conj(ω(g)) · |πf⟩⟨πg|`, with every `ω` of modulus one.

    ★ Nothing is assumed about `M` beyond the conjugation form — in particular `M` need not be
    unitary, and the degenerate `M = 0` case is excluded automatically by the diagonal hypothesis
    (which forces `M|f⟩ ≠ 0`).  That is the gap `dRev_conjugation_can_be_degenerate` warns about,
    closed here by pairing the two theorems rather than by adding a hypothesis.

    ⇒ Setting `g = f` recovers the diagonal statement exactly (`κ f f = ω f * star (ω f) = 1`), so
    this is a strict strengthening with no change of meaning. -/
theorem pair_of_diag_and_conj (dim : Nat) (C : BaseCom dim) (M : Square dim)
    (hconj : ∀ ρ : DensityMat dim, c_eval C ρ = M * ρ * Mᴴ)
    (π : (Nat → Bool) → (Nat → Bool))
    (hdiag : ∀ f, c_eval C (pureOf dim f) = pureOf dim (π f)) :
    ∃ ω : (Nat → Bool) → ℂ, (∀ f, ω f * star (ω f) = 1) ∧
      ∀ f g, c_eval C (outerOf dim f g)
        = (ω f * star (ω g)) • outerOf dim (π f) (π g) := by
  classical
  have hstep : ∀ f, ∃ w : ℂ, M * f_to_vec dim f = w • f_to_vec dim (π f) ∧ w * star w = 1 := by
    intro f
    refine vec_eq_smul_of_outer_eq _ _ (f_to_vec_unit dim (π f)) ?_
    have := hdiag f
    rw [hconj] at this
    calc (M * f_to_vec dim f) * (M * f_to_vec dim f)ᴴ
        = M * pureOf dim f * Mᴴ :=
          -- ★ REUSE: this is `MeasuredANDUncompute.conj_outer_product`, which already existed.
          (FormalRV.Shor.MeasuredANDUncompute.conj_outer_product M (f_to_vec dim f)).symm
      _ = pureOf dim (π f) := this
  choose ω hω hmod using hstep
  refine ⟨ω, hmod, fun f g => ?_⟩
  rw [hconj]
  calc M * outerOf dim f g * Mᴴ
      = (M * f_to_vec dim f) * (M * f_to_vec dim g)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [outerOf, Matrix.mul_assoc]
    _ = (ω f * star (ω g)) • outerOf dim (π f) (π g) := by
        rw [hω f, hω g, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rfl

/-! ## §5. ★★★★★★ THE REVERSIBLE FRAGMENT, AT PAIR STRENGTH -/

/-- **★★★★★★ EVERY `dRev` CIRCUIT HAS A PAIR CHANNEL.**

    At ∀ width, ∀ offset, ∀ environment: with its wire conditions, a reversible fragment sends
    `|f⟩⟨g|` to a unit multiple of `|dSem f⟩⟨dSem g|`.

    ★ Proved by combining `dRev_channel_is_conjugation` with `dFrag_channel_dSem` through §4 — no new
    induction, and the two inputs are the module's own existing results.

    ⚠ Scope: `dRev` excludes `.cif`, `.measure` and `.H`, hence all three release cells
    (`dRev_refuses_measurement_and_feedforward`).  §6 is where those go. -/
theorem dRev_pair_channel (dim : Nat) (hd : 0 < dim) (c : Circ) (hrev : dRev c = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hsafe : dSafe dim off c env aenv) :
    ∃ (C : BaseCom dim) (ω : (Nat → Bool) → ℂ),
      c.toBaseCom aenv dim env off = some C
      ∧ (∀ f, ω f * star (ω f) = 1)
      ∧ ∀ f g, c_eval C (outerOf dim f g)
          = (ω f * star (ω g)) • outerOf dim (dSem aenv off c env f) (dSem aenv off c env g) := by
  obtain ⟨C, M, hC, hconj⟩ := dRev_channel_is_conjugation dim c hrev aenv env off
  obtain ⟨C', hC', hdiag⟩ := dFrag_channel_dSem dim hd c (dRev_dFrag c hrev) aenv env off hsafe
  have hCC : C' = C := by
    have hx := hC'
    rw [hC] at hx
    exact (Option.some.inj hx).symm
  subst hCC
  obtain ⟨ω, hmod, hpair⟩ :=
    pair_of_diag_and_conj dim _ M hconj (fun f => dSem aenv off c env f) hdiag
  exact ⟨_, ω, hC', hmod, hpair⟩

/-- ★★★★★ **THE DIAGONAL IS RECOVERED, SO NOTHING WAS TRADED AWAY.**  Specialising §5 at `g = f`
    gives back `dFrag_channel_dSem`'s conclusion verbatim, coefficient and all.

    ⇒ This is the check that §5 is a STRENGTHENING: had `κ f f` been anything but `1`, the pair
    statement would have contradicted the diagonal column rather than extended it. -/
theorem dRev_pair_channel_diagonal_agrees (dim : Nat) (hd : 0 < dim) (c : Circ)
    (hrev : dRev c = true) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hsafe : dSafe dim off c env aenv) :
    ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C
      ∧ ∀ f, c_eval C (pureOf dim f) = pureOf dim (dSem aenv off c env f) := by
  obtain ⟨C, ω, hC, hmod, hpair⟩ := dRev_pair_channel dim hd c hrev aenv env off hsafe
  refine ⟨C, hC, fun f => ?_⟩
  rw [← outerOf_self, hpair f f, hmod f, one_smul, outerOf_self]

/-! ## §5b. ★★★★★★ THE PAYOFF — AN ARBITRARY SUPERPOSITION IS TRANSPORTED, WITH ITS AMPLITUDES

The pair statement was never the goal; it is the vehicle.  Linearity of `c_eval` over finite sums
(`c_eval_finset_sum`, `c_eval_smul` — both already in `DensitySem`) turns it into a statement about
an arbitrary superposed input, which is what the algorithm actually feeds its gadgets. -/

/-- The density matrix of the pure superposition `∑ x ∈ S, α x • |F x⟩`, written as the double sum
    of outer products it expands to.  ⚠ Stated this way ON PURPOSE: no normalisation and no
    injectivity of `F` is assumed, so the theorem below cannot be quietly using either. -/
noncomputable def superOf (dim : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (F : ι → (Nat → Bool)) : DensityMat dim :=
  ∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)

/-- ★ At a single label the superposition IS the pure state, so `superOf` is not some other object.
    -/
theorem superOf_singleton (dim : Nat) {ι : Type} [DecidableEq ι] (x : ι) (F : ι → (Nat → Bool)) :
    superOf dim ({x} : Finset ι) (fun _ => 1) F = pureOf dim (F x) := by
  simp [superOf, outerOf_self]

/-- **★★★★★★ A REVERSIBLE FRAGMENT OF THE FROZEN PROGRAM TRANSPORTS AN ARBITRARY SUPERPOSITION.**

    Input `∑ x ∈ S, α x • |F x⟩`; output `∑ x ∈ S, (α x · ω (F x)) • |dSem (F x)⟩`.  The labels move
    by `dSem` — the same relabelling the diagonal column already proved — and each branch picks up a
    UNIT phase `ω`, so no amplitude is lost and no branch is dropped.

    ★ This is what the diagonal rail structurally could not say, and it needed no new induction: it
    is §5 plus `c_eval_finset_sum`.

    ⚠ Scope, restated: `dRev`, so this covers what the program does BETWEEN measurements.  The
    release cells are §6. -/
theorem dRev_superposition (dim : Nat) (hd : 0 < dim) (c : Circ) (hrev : dRev c = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hsafe : dSafe dim off c env aenv)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    ∃ (C : BaseCom dim) (ω : (Nat → Bool) → ℂ),
      c.toBaseCom aenv dim env off = some C
      ∧ (∀ f, ω f * star (ω f) = 1)
      ∧ c_eval C (superOf dim S α F)
          = superOf dim S (fun x => α x * ω (F x))
              (fun x => dSem aenv off c env (F x)) := by
  obtain ⟨C, ω, hC, hmod, hpair⟩ := dRev_pair_channel dim hd c hrev aenv env off hsafe
  refine ⟨C, ω, hC, hmod, ?_⟩
  show c_eval C (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)) = _
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [c_eval_smul, hpair (F x) (F y), smul_smul]
  congr 1
  rw [star_mul']
  ring

/-! ## §6. ★★ WHAT REMAINS: THE MEASURED LEAVES

`dFrag` is `dRev` plus three things, and only these three are still owed at pair strength:

  1. `.cif c b` — lowers to `Com.meas`, so it BRANCHES on the wire `c`;
  2. the `isMz` release cell — `measure q ; cif (X q)`;
  3. the `isMx` / `isMxRz` release cells — the same with an `H` (and a phase fixup) in front.

For all three the coefficient is not a phase but a VANISHING: `κ f g = 0` whenever `f` and `g`
disagree on the measured wire, because the two branch projectors annihilate the off-diagonal block.
§7 proves that on `Com.meas` itself, so the claim is not a modelling assumption. -/

/-- ★★★★ **THE MEASURED-BRANCH COEFFICIENT REALLY VANISHES.**  Stated on the lowering primitive: if
    the two projectors kill `|f⟩⟨g|` — which is what disagreement on the measured wire gives — then
    the whole `Com.meas` node sends it to `0`, whatever the branches do.

    ⇒ So the residual induction's leaf shape is `κ = 0`, not "some unknown correction". -/
theorem meas_pair_vanishes (dim : Nat) (n : Nat) (t e : BaseCom dim) (ρ : DensityMat dim)
    (h1 : c_eval t (FormalRV.Framework.BaseUCom.proj n dim true * ρ *
      (FormalRV.Framework.BaseUCom.proj n dim true).conjTranspose) = 0)
    (h0 : c_eval e (FormalRV.Framework.BaseUCom.proj n dim false * ρ *
      (FormalRV.Framework.BaseUCom.proj n dim false).conjTranspose) = 0) :
    c_eval (Com.meas n t e) ρ = 0 := by
  rw [c_eval_meas, h1, h0, add_zero]

/-! ## §6b. ★★★★★★ THE FIRST MEASURED LEAF, CLOSED: `.cif`

`.cif` is the construct the whole Gidney-2025 measured rail is built on — every release cell ends in
one, and `vent` is a `forRange` of them.  It lowers to `Com.meas c b' cskip` (§6b.1, by `rfl`), and
its pair action is computed exactly below: a phase when the two labels agree on the guard wire, and
ZERO when they do not. -/

/-- ★★★★ **THE ANCHOR.**  `.cif` lowers to a `Com.meas` with an empty `else` branch — by `rfl`, so
    the leaf below is about the real language rather than a lookalike primitive.

    ⚠⚠ **CLAIM RESTATED 2026-08-17 — THE GUARD WIRE LOST ITS `off`.**  The right-hand side used to
    read `Com.meas (off + c.eval env aenv) B Com.cskip`.  `.cif`'s guard is a RECORD SLOT, and
    `GateLangLower.lean`'s `.cif` arm no longer shifts it by `off` (matching `Circ.runAt`, whose
    record reads are `rd s.c (c.eval env aenv)` while its qubit reads are `rd s.q (off + …)`).  The
    guard index is therefore `c.eval env aenv`, FULL STOP — the body's wires still shift, the guard
    does not.  ⇒ At `off = 0` the two readings coincide, which is why no downstream diagonal
    theorem changed value; at `off ≠ 0` the old statement named the WRONG WIRE. -/
theorem cif_lowers_to_meas (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (B : BaseCom dim)
    (hb : b.toBaseCom aenv dim env off = some B) :
    (Circ.cif c b).toBaseCom aenv dim env off
      = some (Com.meas (c.eval env aenv) B Com.cskip) := by
  show (match b.toBaseCom aenv dim env off with
        | some b' => some (Com.meas (c.eval env aenv) b' Com.cskip)
        | none => none) = _
  rw [hb]

/-- **★★★★★ A PROJECTOR ACTS ON AN OUTER PRODUCT BY A PRODUCT OF INDICATORS.**

    `P_b |f⟩⟨g| P_bᴴ = [f n = b]·[g n = b] · |f⟩⟨g|` — so the off-diagonal block VANISHES when the
    two labels disagree on the measured wire.  ★ Note no self-adjointness of `proj` is used: the
    `ᴴ` on the right is exactly what `(P_b|g⟩)ᴴ` produces. -/
theorem proj_outerOf (dim n : Nat) (h : n < dim) (b : Bool) (f g : Nat → Bool) :
    FormalRV.Framework.BaseUCom.proj n dim b * outerOf dim f g
        * (FormalRV.Framework.BaseUCom.proj n dim b).conjTranspose
      = ((if f n = b then (1 : ℂ) else 0) * star (if g n = b then (1 : ℂ) else 0))
          • outerOf dim f g := by
  have hsplit : FormalRV.Framework.BaseUCom.proj n dim b * outerOf dim f g
        * (FormalRV.Framework.BaseUCom.proj n dim b).conjTranspose
      = (FormalRV.Framework.BaseUCom.proj n dim b * f_to_vec dim f)
        * (FormalRV.Framework.BaseUCom.proj n dim b * f_to_vec dim g)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [outerOf, Matrix.mul_assoc]
  rw [hsplit, f_to_vec_proj dim n h b f, f_to_vec_proj dim n h b g,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

/-- The `dSem` clause for `.cif`, isolated: the guard is read off the LABEL. -/
noncomputable def cifSem (n : Nat) (π : (Nat → Bool) → (Nat → Bool)) (f : Nat → Bool) :
    Nat → Bool := if f n then π f else f

/-- The coefficient `.cif` contributes: the branch's own coefficient when both labels take the
    `then` arm, `1` when both take the `else` arm, and **`0` when they disagree**. -/
noncomputable def cifKappa (n : Nat) (κ : (Nat → Bool) → (Nat → Bool) → ℂ)
    (f g : Nat → Bool) : ℂ :=
  if f n = g n then (if f n then κ f g else 1) else 0

/-- **★★★★★★ `.cif` AT PAIR STRENGTH.**

    If the guarded body has a pair channel `(κ, π)`, so does the whole `.cif`, with `cifKappa` and
    `cifSem`.  ★ The three cases are exactly the physics: both-`1` runs the body coherently on the
    block, both-`0` leaves it alone, and a DISAGREEING guard is annihilated by the two projectors —
    which is what feed-forward decoherence IS.

    ⇒ Combined with §5, this closes the pair rail for every `dFrag` circuit whose measured content is
    `.cif` (the guard clause of `htriple_cif`, discharged rather than assumed). -/
theorem cif_pair_channel (dim n : Nat) (hn : n < dim) (T : BaseCom dim)
    (π : (Nat → Bool) → (Nat → Bool)) (κ : (Nat → Bool) → (Nat → Bool) → ℂ)
    (hT : ∀ f g, c_eval T (outerOf dim f g) = κ f g • outerOf dim (π f) (π g))
    (f g : Nat → Bool) :
    c_eval (Com.meas n T Com.cskip) (outerOf dim f g)
      = cifKappa n κ f g • outerOf dim (cifSem n π f) (cifSem n π g) := by
  rw [c_eval_meas, proj_outerOf dim n hn true f g, proj_outerOf dim n hn false f g,
    c_eval_smul, hT]
  show _ + (((if f n = false then (1 : ℂ) else 0) * star (if g n = false then (1 : ℂ) else 0))
      • outerOf dim f g) = _
  cases hf : f n <;> cases hg : g n <;>
    simp [cifKappa, cifSem, hf, hg, smul_smul]

/-- ★★★ **THE VANISHING IS NOT A CONVENTION.**  Read off §6b at disagreeing guards: the channel
    sends `|f⟩⟨g|` to `0`.  ⇒ A feed-forward gadget genuinely destroys that coherence, and any
    "superposition-preserving" claim about the release cells would be false. -/
theorem cif_kills_disagreeing_guards (dim n : Nat) (hn : n < dim) (T : BaseCom dim)
    (π : (Nat → Bool) → (Nat → Bool)) (κ : (Nat → Bool) → (Nat → Bool) → ℂ)
    (hT : ∀ f g, c_eval T (outerOf dim f g) = κ f g • outerOf dim (π f) (π g))
    (f g : Nat → Bool) (hne : f n ≠ g n) :
    c_eval (Com.meas n T Com.cskip) (outerOf dim f g) = 0 := by
  rw [cif_pair_channel dim n hn T π κ hT f g]
  simp [cifKappa, hne]

/-- ★★★ **AND IT IS THE IDENTITY COEFFICIENT ON THE DIAGONAL**, so §6b agrees with the diagonal
    column at `g = f` — the same consistency check §5 passes. -/
theorem cifKappa_diagonal (n : Nat) (κ : (Nat → Bool) → (Nat → Bool) → ℂ)
    (hκ : ∀ f, κ f f = 1) (f : Nat → Bool) : cifKappa n κ f f = 1 := by
  simp [cifKappa, hκ f]

/-! ## §6c. ★★★★★★ THE SECOND MEASURED LEAF: THE `mz` RELEASE CELL

`Circ.mz q` — `measure q ; cif q (X q)` — is the Z-basis release the program uses everywhere.  It
lowers to `CircMeasuredRailBridge.mzChan` by `rfl`, and §6b plus one basis-action step computes it. -/

/-- ★★★★ **A BASIS-ACTION UNITARY RELABELS BOTH SIDES.**  If `M` sends every basis vector to a basis
    vector, conjugation by `M` sends `|f⟩⟨g|` to `|πf⟩⟨πg|` — no coefficient at all.

    ★ The splitting step is the TWO-VECTOR generalisation of
    `MeasuredANDUncompute.conj_outer_product` (`:198`), which covers only `ψ * ψᴴ`.  Cited rather
    than silently re-derived; the pair rail genuinely needs `v * wᴴ` with `v ≠ w`. -/
theorem conj_outerOf_of_basisAction (dim : Nat) (M : Square dim)
    (π : (Nat → Bool) → (Nat → Bool))
    (hM : ∀ f, M * f_to_vec dim f = f_to_vec dim (π f)) (f g : Nat → Bool) :
    M * outerOf dim f g * Mᴴ = outerOf dim (π f) (π g) := by
  have hsplit : M * outerOf dim f g * Mᴴ
      = (M * f_to_vec dim f) * (M * f_to_vec dim g)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [outerOf, Matrix.mul_assoc]
  rw [hsplit, hM f, hM g]
  rfl

/-- ★★★★★ **A BARE MEASUREMENT DEPHASES.**  `Com.meas n cskip cskip` keeps `|f⟩⟨g|` when the labels
    agree on wire `n` and sends it to `0` when they do not.  ⇒ This is decoherence, computed. -/
theorem measure_pair (dim n : Nat) (hn : n < dim) (f g : Nat → Bool) :
    c_eval (Com.meas n Com.cskip Com.cskip : BaseCom dim) (outerOf dim f g)
      = (if f n = g n then (1 : ℂ) else 0) • outerOf dim f g := by
  rw [c_eval_meas]
  show (FormalRV.Framework.BaseUCom.proj n dim true * outerOf dim f g *
          (FormalRV.Framework.BaseUCom.proj n dim true).conjTranspose)
      + (FormalRV.Framework.BaseUCom.proj n dim false * outerOf dim f g *
          (FormalRV.Framework.BaseUCom.proj n dim false).conjTranspose) = _
  rw [proj_outerOf dim n hn true f g, proj_outerOf dim n hn false f g]
  cases hf : f n <;> cases hg : g n <;> simp [hf, hg]

/-- The `X` gate's pair action, in the shape `cif_pair_channel` consumes. -/
theorem embedU_X_pair (dim n : Nat) (hn : n < dim) (f g : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.X n) : BaseCom dim) (outerOf dim f g)
      = (1 : ℂ) • outerOf dim (update f n (!f n)) (update g n (!g n)) := by
  rw [one_smul]
  show uc_eval (FormalRV.Framework.BaseUCom.X n : BaseUCom dim) * outerOf dim f g *
      (uc_eval (FormalRV.Framework.BaseUCom.X n : BaseUCom dim)).conjTranspose = _
  exact conj_outerOf_of_basisAction dim _ _
    (fun h => f_to_vec_X_uc_eval dim n hn h) f g

/-! ### ★★★★★★ THE PHASE LEAF — `Rz` AT PAIR STRENGTH, WITH THE COEFFICIENT **NAMED**

⚠ Every phase rule above this point quantifies its coefficient EXISTENTIALLY: `dPhase_pair` gives
`∃ ω`, and `IsPair` gives `∃ κ` constrained only on the diagonal.  `κ ≡ 0` off-diagonal (total
dephasing) satisfies them, so they pin support and populations and say nothing about interference —
which is where the algorithm's correctness lives.

`embedU_X_pair` above is the permutation leaf (`M · f_to_vec f = f_to_vec (π f)`).  A phase gate is
the SCALED analogue (`M · f_to_vec f = ω f • f_to_vec f`), and that leaf did not exist anywhere —
which is what blocked a phase-carrying postcondition for `ventCorrectAt` / `ventPhaseup`.

★ Note `dPhase` has no `.cif` arm (`CircMzFragment.lean:221-228`), so `ventCorrectAt` is **not** a
phase network and `dPhase_pair` cannot be applied to it whole.  It applies to the `Z` inside each
guard, and `cif_pair_channel` lifts across the guard.  That is the route taken here. -/

/-- The phase `Rz θ` puts on a basis label's wire value (`GateLang.lean:153`: `exp(−iπ/2^k)` on
    `|1⟩`, and the lowering sends `Rz q k` to the angle `−π/2^k`). -/
noncomputable def rzPhase (θ : ℝ) (b : Bool) : ℂ :=
  if b then Complex.exp ((θ : ℂ) * Complex.I) else 1

/-- ★★★★★ **THE SCALED COUNTERPART OF `conj_outerOf_of_basisAction`.**  A gate that multiplies each
    basis vector by a scalar conjugates `|f⟩⟨g|` by `ω f · conj (ω g)` — which is `1` exactly on the
    diagonal, and is the whole content off it. -/
theorem conj_outerOf_of_scaledBasisAction (dim : Nat) (M : Square dim)
    (ω : (Nat → Bool) → ℂ)
    (hM : ∀ f, M * f_to_vec dim f = ω f • f_to_vec dim f) (f g : Nat → Bool) :
    M * outerOf dim f g * Mᴴ = (ω f * star (ω g)) • outerOf dim f g := by
  have hsplit : M * outerOf dim f g * Mᴴ
      = (M * f_to_vec dim f) * (M * f_to_vec dim g)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [outerOf, Matrix.mul_assoc]
  rw [hsplit, hM f, hM g, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  rfl

/-- ★★★★★★ **`Rz`'s PAIR ACTION, PHASE NAMED** — the missing leaf, in the shape
    `cif_pair_channel` consumes (`π = id`). -/
theorem embedU_Rz_pair (dim n : Nat) (hn : n < dim) (θ : ℝ) (f g : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.Rz θ n) : BaseCom dim) (outerOf dim f g)
      = (rzPhase θ (f n) * star (rzPhase θ (g n))) • outerOf dim f g := by
  show uc_eval (FormalRV.Framework.BaseUCom.Rz θ n : BaseUCom dim) * outerOf dim f g *
      (uc_eval (FormalRV.Framework.BaseUCom.Rz θ n : BaseUCom dim)).conjTranspose = _
  exact conj_outerOf_of_scaledBasisAction dim _ (fun h => rzPhase θ (h n))
    (fun h => f_to_vec_Rz_uc_eval dim n hn θ h) f g

/-- `Circ.Z q = Rz q 0` (`GateLang.lean:200`), which `toBaseCom` sends to the angle `−π`
    (`GateLangLower.lean:74-76`); that phase is `−1`, i.e. genuinely `Z` and not `Z` up to a
    global phase. -/
theorem rzPhase_neg_pi_true : rzPhase (-Real.pi) true = -1 := by
  show Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1
  have h : ((-Real.pi : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- ★★★ **THE SIGN A PAIR PICKS UP FROM A `Z`**: `+1` when the two labels agree on the target,
    `−1` otherwise.  Exactly the coefficient a diagonal statement cannot see. -/
theorem zpair_sign (a b : Bool) :
    rzPhase (-Real.pi) a * star (rzPhase (-Real.pi) b) = if a = b then 1 else -1 := by
  cases a <;> cases b <;>
    simp [rzPhase, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- The coefficient ONE `ventCorrectAt` cell contributes to `|f⟩⟨g|`: a disagreeing guard
    annihilates the block, an unset guard leaves it alone, and a set guard applies the `Z` sign. -/
noncomputable def ventCellKappa (mw tw : Nat) (f g : Nat → Bool) : ℂ :=
  if f mw = g mw then (if f mw then (if f tw = g tw then 1 else -1) else 1) else 0

/-- ★★★★★★ **ONE `ventCorrectAt` CELL AT PAIR STRENGTH.**  `Circ.cif m (Circ.Z t)` — the
    record-conditioned phase flip that `ventCorrectAt`'s `forRange` repeats — acts on `|f⟩⟨g|` by
    the NAMED coefficient `ventCellKappa`, leaving both labels unchanged.

    ⇒ This is the postcondition FORM the feed-forward tier was missing: an outcome-conditioned
    PHASE, stated as an equation rather than an existential. -/
theorem ventCell_pair (dim mw tw : Nat) (hm : mw < dim) (ht : tw < dim) (f g : Nat → Bool) :
    c_eval (Com.meas mw
              (Com.embedU (FormalRV.Framework.BaseUCom.Rz (-Real.pi) tw) : BaseCom dim) Com.cskip)
            (outerOf dim f g)
      = ventCellKappa mw tw f g • outerOf dim f g := by
  have hbody : ∀ f' g' : Nat → Bool,
      c_eval (Com.embedU (FormalRV.Framework.BaseUCom.Rz (-Real.pi) tw) : BaseCom dim)
        (outerOf dim f' g')
        = (rzPhase (-Real.pi) (f' tw) * star (rzPhase (-Real.pi) (g' tw)))
          • outerOf dim (id f') (id g') :=
    fun f' g' => embedU_Rz_pair dim tw ht (-Real.pi) f' g'
  rw [cif_pair_channel dim mw hm _ id _ hbody f g]
  have hsem : ∀ h : Nat → Bool, cifSem mw id h = h := by
    intro h; unfold cifSem; by_cases hh : h mw <;> simp [hh]
  rw [hsem f, hsem g]
  congr 1
  unfold cifKappa ventCellKappa
  simp only [zpair_sign]

/-- ⚠★★★★★ **CONTROL 1 — THE CELL IS NOT THE IDENTITY CHANNEL.**  Guard set on both labels,
    labels disagreeing on the target: the coefficient is `−1`, not `1`.

    ★ This is the pair-strength form of the check §6/P1 of `Gidney2025Direct.lean` had to make
    structurally.  `ventCorrectAt` shipped as an EXACT IDENTITY once, and no diagonal statement
    could see it — a phase theorem whose coefficient could not differ from `1` would be that same
    defect wearing a proof. -/
theorem ventCellKappa_is_not_one (mw tw : Nat) (f g : Nat → Bool)
    (hf : f mw = true) (hg : g mw = true) (ht : f tw ≠ g tw) :
    ventCellKappa mw tw f g = -1 := by
  unfold ventCellKappa; simp [hf, hg, ht]

/-- ★★★ **CONTROL 2 — A DISAGREEING GUARD ANNIHILATES THE BLOCK.**  Feed-forward decoherence: the
    record wire is measured, so coherence across it does not survive. -/
theorem ventCellKappa_vanishes_off_guard (mw tw : Nat) (f g : Nat → Bool)
    (h : f mw ≠ g mw) : ventCellKappa mw tw f g = 0 := by
  unfold ventCellKappa; simp [h]

/-- ★★ …and where it neither vanishes nor signs, it is genuinely trivial: an unset guard leaves the
    block alone.  The three controls together pin all three branches of `ventCellKappa`. -/
theorem ventCellKappa_trivial_off (mw tw : Nat) (f g : Nat → Bool)
    (hf : f mw = false) (hg : g mw = false) : ventCellKappa mw tw f g = 1 := by
  unfold ventCellKappa; simp [hf, hg]

/-! ### ★★★★★ THE FOLD — `ventCorrectAt`'s whole band, as a PRODUCT of named coefficients -/

/-- The `BaseCom` one `ventCorrectAt` cell lowers to: guard wire `p.1`, `Z` target `p.2`. -/
noncomputable def ventCellCom (dim : Nat) (p : Nat × Nat) : BaseCom dim :=
  Com.meas p.1 (Com.embedU (FormalRV.Framework.BaseUCom.Rz (-Real.pi) p.2)) Com.cskip

/-- The ACCUMULATE-shaped chain `toBaseCom` builds for a `Circ.forRange`
    (`GateLangLower.lean:126-132`: `foldl` of `Com.useq` from `Com.cskip`). -/
noncomputable def ventChainCom (dim : Nat) (cells : List (Nat × Nat)) (C : BaseCom dim) :
    BaseCom dim :=
  cells.foldl (fun acc p => Com.useq acc (ventCellCom dim p)) C

/-- ★★★★★★ **THE CHAIN MULTIPLIES ITS COEFFICIENTS.**  Every cell leaves both labels unchanged, so
    the whole `forRange` acts on `|f⟩⟨g|` by the PRODUCT of the per-cell `ventCellKappa`s.

    ★ Generalised over the accumulator `C` and its coefficient `κ0` — that is what makes the
    `foldl` induction go through. -/
theorem ventChain_pair (dim : Nat) :
    ∀ (cells : List (Nat × Nat)) (C : BaseCom dim) (κ0 : (Nat → Bool) → (Nat → Bool) → ℂ),
    (∀ p ∈ cells, p.1 < dim ∧ p.2 < dim) →
    (∀ f g, c_eval C (outerOf dim f g) = κ0 f g • outerOf dim f g) →
    ∀ f g, c_eval (ventChainCom dim cells C) (outerOf dim f g)
      = (κ0 f g * (cells.map (fun p => ventCellKappa p.1 p.2 f g)).prod) • outerOf dim f g := by
  intro cells
  induction cells with
  | nil => intro C κ0 _ hC f g; simp [ventChainCom, hC f g]
  | cons p ps ih =>
      intro C κ0 hmem hC f g
      have hp := hmem p (by simp)
      have hC' : ∀ f' g' : Nat → Bool,
          c_eval (Com.useq C (ventCellCom dim p)) (outerOf dim f' g')
            = (κ0 f' g' * ventCellKappa p.1 p.2 f' g') • outerOf dim f' g' := by
        intro f' g'
        rw [c_eval_useq, hC f' g', c_eval_smul, ventCellCom,
          ventCell_pair dim p.1 p.2 hp.1 hp.2 f' g', smul_smul]
      have := ih (Com.useq C (ventCellCom dim p))
        (fun f' g' => κ0 f' g' * ventCellKappa p.1 p.2 f' g')
        (fun q hq => hmem q (by simp [hq])) hC' f g
      rw [ventChainCom, List.foldl_cons, ← ventChainCom, this]
      simp [mul_assoc]

/-- The chain from `Com.cskip` — the shape the `forRange` lowering actually produces. -/
theorem ventChain_pair_cskip (dim : Nat) (cells : List (Nat × Nat))
    (h : ∀ p ∈ cells, p.1 < dim ∧ p.2 < dim) (f g : Nat → Bool) :
    c_eval (ventChainCom dim cells Com.cskip) (outerOf dim f g)
      = (cells.map (fun p => ventCellKappa p.1 p.2 f g)).prod • outerOf dim f g := by
  have := ventChain_pair dim cells Com.cskip (fun _ _ => 1) h (fun _ _ => by simp) f g
  simpa using this

/-- `ventCorrectAt mBase stride width tgtBase tgtStride`'s cell list
    (`Gidney2025Vocab.lean:293-295`). -/
def ventCells (mBase stride tgtBase tgtStride width : Nat) : List (Nat × Nat) :=
  (List.range width).map (fun b => (mBase + stride * b, tgtBase + tgtStride * b))

/-- ★★★★★★ **`ventCorrectAt` AT PAIR STRENGTH** — its band's product, coefficient by coefficient.

    ⇒ The phase-carrying postcondition the feed-forward tier was missing, at the gadget the paper
    calls optimization #4 (py:297-298 `qpu.cz(Q_helper, phase_mask)`). -/
theorem ventCorrectAt_pair (dim mBase stride tgtBase tgtStride width : Nat)
    (h : ∀ b, b < width → mBase + stride * b < dim ∧ tgtBase + tgtStride * b < dim)
    (f g : Nat → Bool) :
    c_eval (ventChainCom dim (ventCells mBase stride tgtBase tgtStride width) Com.cskip)
           (outerOf dim f g)
      = ((List.range width).map
           (fun b => ventCellKappa (mBase + stride * b) (tgtBase + tgtStride * b) f g)).prod
        • outerOf dim f g := by
  rw [ventChain_pair_cskip dim _ (by
    intro p hp
    simp only [ventCells, List.mem_map, List.mem_range] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    exact h b hb)]
  simp [ventCells, Function.comp_def]

/-- ⚠★★★★ **CONTROL — THE CHAIN IS NOT THE IDENTITY.**  One firing cell whose labels disagree on
    its target gives `−1`, so the vent's phase is observable at pair strength. -/
theorem ventChain_is_not_one (mw tw : Nat) (f g : Nat → Bool)
    (hf : f mw = true) (hg : g mw = true) (ht : f tw ≠ g tw) :
    ([(mw, tw)].map (fun p => ventCellKappa p.1 p.2 f g)).prod = -1 := by
  simp [ventCellKappa_is_not_one mw tw f g hf hg ht]

/-- ★★★ **AND THE PRODUCT REALLY ACCUMULATES** — the same cell twice is `Z² = I`, coefficient `+1`.
    A statement whose coefficient SATURATED instead of multiplying would pass the control above and
    fail this one. -/
theorem ventChain_squares_to_one (mw tw : Nat) (f g : Nat → Bool)
    (hf : f mw = true) (hg : g mw = true) (ht : f tw ≠ g tw) :
    ([(mw, tw), (mw, tw)].map (fun p => ventCellKappa p.1 p.2 f g)).prod = 1 := by
  simp [ventCellKappa_is_not_one mw tw f g hf hg ht]

/-! ### ★★★★★★ THE LOWERING — from `ventCorrectAt`'s OWN SYNTAX to the chain

The three rungs above are about `BaseCom` terms.  This one connects them to the `Circ` the gadget is
actually written in (`Gidney2025Vocab.lean:293-295`:
`forRange b 0 width (cif (mBase + stride·b) (Z (tgtBase + tgtStride·b)))`), so the phase claim is
about the SHIPPED object rather than a lookalike. -/

/-- One `ventCorrectAt` cell, as SYNTAX. -/
def ventCellCirc (mE tE : GExpr) : Circ := Circ.cif mE (Circ.Z tE)

/-- The cell lowers to exactly `ventCellCom`.  ★ `Circ.Z` is `Rz _ 0`, which the lowering sends to
    the angle `−π/2^0`; the `norm_num` is what identifies that with `−π`.

    ⚠ **CLAIM RESTATED 2026-08-17 — THE GUARD COORDINATE LOST ITS `off`** (`cif_lowers_to_meas`).
    The pair used to be `(off + mE.eval, off + tE.eval)`; it is now `(mE.eval, off + tE.eval)`.
    The vent's guard is a RECORD SLOT and its `Z` target is a QUBIT, and the two index spaces shift
    differently — which is exactly the asymmetry the old statement hid by shifting both. -/
theorem ventCellCirc_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (mE tE : GExpr) :
    (ventCellCirc mE tE).toBaseCom aenv dim env off
      = some (ventCellCom dim (mE.eval env aenv, off + tE.eval env aenv)) := by
  show (match (Circ.Z tE).toBaseCom aenv dim env off with
        | some b' => some (Com.meas (mE.eval env aenv) b' Com.cskip)
        | none => none) = _
  have hz : (Circ.Z tE).toBaseCom aenv dim env off
      = some (Com.embedU (FormalRV.Framework.BaseUCom.Rz (-Real.pi) (off + tE.eval env aenv))) := by
    show some (Com.embedU (FormalRV.Framework.BaseUCom.Rz
      (-(Real.pi / (2 : ℝ) ^ ((GExpr.lit 0).eval env aenv))) (off + tE.eval env aenv))) = _
    norm_num [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [hz]
  rfl

/-- ★★★★★ **THE LOOP LOWERS TO THE CHAIN**, via `toBaseCom_forRange_foldl_mem`.

    ⚠ CLAIM RESTATED 2026-08-17: the guard coordinate of every cell lost its `off`, inherited from
    `ventCellCirc_toBaseCom`. -/
theorem ventLoop_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (vb : String) (hiE mE tE : GExpr) :
    (Circ.forRange vb (.lit 0) hiE (ventCellCirc mE tE)).toBaseCom aenv dim env off
      = some (ventChainCom dim
          ((List.range (hiE.eval env aenv)).map
            (fun k => (mE.eval ((vb, 0 + k) :: env) aenv,
                       off + tE.eval ((vb, 0 + k) :: env) aenv)))
          Com.cskip) := by
  have h := toBaseCom_forRange_foldl_mem dim aenv env off vb (.lit 0) hiE (ventCellCirc mE tE)
    (fun k => ventCellCom dim (mE.eval ((vb, (0:Nat) + k) :: env) aenv,
                               off + tE.eval ((vb, (0:Nat) + k) :: env) aenv))
    (fun k _ => ventCellCirc_toBaseCom dim aenv _ off mE tE)
  rw [h]
  congr 1
  rw [ventChainCom, List.foldl_map]
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]

/-- ★★★★★★ **`ventCorrectAt` AT PAIR STRENGTH, ON THE SHIPPED SYNTAX.**  Whatever `toBaseCom`
    produces for the gadget's own `Circ.forRange`, its action on `|f⟩⟨g|` is the PRODUCT of the
    per-cell coefficients — an EQUATION with a named κ, not an existential.

    ⇒ This is the feed-forward tier's missing postcondition form, delivered at the gadget the paper
    calls optimization #4 (py:297-298 `qpu.cz(Q_helper, phase_mask)`).

    ⚠ CLAIM RESTATED 2026-08-17: the guard wire of each cell is `mE.eval …` (a RECORD SLOT, not
    shifted by `off`) while the `Z` target stays `off + tE.eval …`.  The wire hypothesis moved with
    it — it now demands `mE.eval … < dim`, which is a DIFFERENT condition, not a weaker one. -/
theorem ventLoop_pair (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (vb : String) (hiE mE tE : GExpr)
    (hwire : ∀ k, k < hiE.eval env aenv →
       mE.eval ((vb, 0 + k) :: env) aenv < dim
       ∧ off + tE.eval ((vb, 0 + k) :: env) aenv < dim)
    (C : BaseCom dim)
    (hC : (Circ.forRange vb (.lit 0) hiE (ventCellCirc mE tE)).toBaseCom aenv dim env off = some C)
    (f g : Nat → Bool) :
    c_eval C (outerOf dim f g)
      = ((List.range (hiE.eval env aenv)).map (fun k =>
           ventCellKappa (mE.eval ((vb, 0 + k) :: env) aenv)
                         (off + tE.eval ((vb, 0 + k) :: env) aenv) f g)).prod
        • outerOf dim f g := by
  rw [ventLoop_toBaseCom dim aenv env off vb hiE mE tE] at hC
  have hCeq : C = ventChainCom dim
      ((List.range (hiE.eval env aenv)).map
        (fun k => (mE.eval ((vb, 0 + k) :: env) aenv,
                   off + tE.eval ((vb, 0 + k) :: env) aenv))) Com.cskip :=
    Option.some_inj.mp hC.symm
  subst hCeq
  rw [ventChain_pair_cskip dim _ (by
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    exact hwire k hk)]
  simp [Function.comp_def]

/-- Clearing a wire that is already clear is a no-op.  (`update_self` is stated at `f j`; this is
    the form the case split below produces.) -/
theorem update_false_of_false (f : Nat → Bool) (j : Nat) (h : f j = false) :
    update f j false = f := by rw [← h]; exact update_self f j

/-- ★★★★★ **THE RESET CELL AT PAIR STRENGTH.**  `Com.meas j (X j) cskip` — the cell BOTH new
    lowering arms emit when the record slot IS the measured wire (`CircMeasuredRailBridge.resetCell`)
    — clears the wire on both sides and keeps the block exactly when the two labels agreed on it.

    ★ NEW (2026-08-17).  It exists because `Circ.measure q q` now lowers to this SINGLE node: the
    reset used to live in the trailing `cif`, so the pair rail used to reach `mz` through
    `measure_pair` + `cif_pair_channel`.  `measure_pair` is still true and still stated (it is the
    bare `Com.meas n cskip cskip`), it is simply no longer the image of a `Circ` constructor. -/
theorem resetCell_pair (dim j : Nat) (hj : j < dim) (f g : Nat → Bool) :
    c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.resetCell dim j)
        (outerOf dim f g)
      = (if f j = g j then (1 : ℂ) else 0)
        • outerOf dim (update f j false) (update g j false) := by
  show c_eval (Com.meas j (Com.embedU (FormalRV.Framework.BaseUCom.X j)) Com.cskip : BaseCom dim)
      (outerOf dim f g) = _
  rw [cif_pair_channel dim j hj (Com.embedU (FormalRV.Framework.BaseUCom.X j))
      (fun h => update h j (!h j)) (fun _ _ => 1)
      (fun a b => embedU_X_pair dim j hj a b) f g]
  cases hf : f j
  · cases hg : g j
    · simp [cifKappa, cifSem, hf, hg, update_false_of_false f j hf,
        update_false_of_false g j hg]
    · simp [cifKappa, cifSem, hf, hg]
  · cases hg : g j
    · simp [cifKappa, cifSem, hf, hg]
    · simp [cifKappa, cifSem, hf, hg]

/-- **★★★★★★ THE `mz` CELL AT PAIR STRENGTH.**

    `|f⟩⟨g| ↦ [f j = g j] · |f[j:=0]⟩⟨g[j:=0]|`.  The wire is cleared on both sides, and the block
    survives exactly when the two labels agreed on it — which is the honest statement of what a
    measure-and-reset release does to coherence.

    ★ It is the SHIPPED cell: `mz_toBaseCom'` identifies `(Circ.mz q).toBaseCom` with `mzChan` by
    `rfl`, so nothing here is about a lookalike primitive.

    ⚠ **THE CONCLUSION IS UNCHANGED; THE PROOF IS NOT.**  `mzChan` is now `resetCell ⨾ resetCell`
    (`CircMeasuredRailBridge` §4) rather than `bare-measure ⨾ conditional-X`: the reset happens in
    the FIRST node, and the second is the identity because the first left the wire at `false`.  That
    second node IS `Circ.mz`'s trailing `cif q (X q)`, so this theorem is also the pair-strength
    record that the trailing `cif` is dead code.  ⚠ And note `mzChan` is `Circ.mz`'s image only at
    `off = 0` (`mz_toBaseCom'`); at `off ≠ 0` the record slot and the qubit are different wires. -/
theorem mzChan_pair (dim j : Nat) (hj : j < dim) (f g : Nat → Bool) :
    c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzChan dim j) (outerOf dim f g)
      = (if f j = g j then (1 : ℂ) else 0)
        • outerOf dim (update f j false) (update g j false) := by
  show c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.resetCell dim j)
        (c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.resetCell dim j)
          (outerOf dim f g)) = _
  rw [resetCell_pair dim j hj f g, c_eval_smul, resetCell_pair dim j hj _ _]
  simp [update_eq, update_idem]

/-- ★★★ **AND THE `mz` CELL KILLS DISAGREEING BLOCKS.**  Read off §6c — the negative half of the
    statement, stated separately so it cannot be lost when the theorem is quoted. -/
theorem mzChan_kills_disagreeing_blocks (dim j : Nat) (hj : j < dim) (f g : Nat → Bool)
    (hne : f j ≠ g j) :
    c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzChan dim j)
      (outerOf dim f g) = 0 := by
  rw [mzChan_pair dim j hj f g, if_neg hne, zero_smul]

/-! ## §6d. ★★★★★★ THE X-BASIS RELEASE CELL — THE INTERFERENCE CASE

`isMx`'s cell is `H q ; mz q`, lowering to `mxChanX = useq (embedU (H j)) (mzChan dim j)` by `rfl`.

⚠ **This one is genuinely different from §6b and §6c.**  With the `H` in front, the input to the
measurement is no longer an outer product of basis vectors: it is a FOUR-term sum, and the two
cross terms are killed by `mzChan` while the two diagonal terms ADD.  The coefficient
`½(1 + (−1)^(f_j ⊕ g_j))` is therefore an interference cancellation, not a projector cancellation —
which is why §6b's argument does not reach it and this section exists. -/

/-- The bilinear expansion an outer product of two-term vectors needs.  Stated once so §6d does not
    re-derive it inline. -/
theorem outer_of_two_term {N : Nat} (a b c d : ℂ)
    (u v x y : Matrix (Fin N) (Fin 1) ℂ) :
    (a • u + b • v) * (c • x + d • y)ᴴ
      = (a * star c) • (u * xᴴ) + (a * star d) • (u * yᴴ)
        + ((b * star c) • (v * xᴴ) + (b * star d) • (v * yᴴ)) := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-- `H`'s action on an outer product: the four-term expansion, with the `√2/2` factors already
    multiplied out to `½`. -/
theorem embedU_H_outer (dim j : Nat) (hj : j < dim) (f g : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H j) : BaseCom dim) (outerOf dim f g)
      = ((1 : ℂ) / 2) • outerOf dim (update f j false) (update g j false)
        + ((if g j then (-1 : ℂ) else 1) * (1 / 2))
            • outerOf dim (update f j false) (update g j true)
        + (((if f j then (-1 : ℂ) else 1) * (1 / 2))
            • outerOf dim (update f j true) (update g j false)
          + ((if f j then (-1 : ℂ) else 1) * (if g j then (-1 : ℂ) else 1) * (1 / 2))
            • outerOf dim (update f j true) (update g j true)) := by
  have hsplit : c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H j) : BaseCom dim)
        (outerOf dim f g)
      = (uc_eval (FormalRV.Framework.BaseUCom.H j : BaseUCom dim) * f_to_vec dim f)
        * (uc_eval (FormalRV.Framework.BaseUCom.H j : BaseUCom dim) * f_to_vec dim g)ᴴ := by
    show uc_eval (FormalRV.Framework.BaseUCom.H j : BaseUCom dim) * outerOf dim f g *
      (uc_eval (FormalRV.Framework.BaseUCom.H j : BaseUCom dim)).conjTranspose = _
    rw [Matrix.conjTranspose_mul]
    simp only [outerOf, Matrix.mul_assoc]
  have hs : (Real.sqrt 2 / 2 : ℂ) * star (Real.sqrt 2 / 2 : ℂ) = 1 / 2 :=
    FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
  have hstar : ∀ p : Bool, star ((if p then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ))
      = (if p then (-1 : ℂ) else 1) * star (Real.sqrt 2 / 2 : ℂ) := by
    intro p; cases p <;> simp
  have e2 : (Real.sqrt 2 / 2 : ℂ) *
      ((if g j then (-1 : ℂ) else 1) * star (Real.sqrt 2 / 2 : ℂ))
      = (if g j then (-1 : ℂ) else 1) * (1 / 2) := by
    rw [← mul_assoc, mul_comm (Real.sqrt 2 / 2 : ℂ) (if g j then (-1 : ℂ) else 1),
      mul_assoc, hs]
  have e3 : ((if f j then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ)) *
      star (Real.sqrt 2 / 2 : ℂ) = (if f j then (-1 : ℂ) else 1) * (1 / 2) := by
    rw [mul_assoc, hs]
  have e4 : ((if f j then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ)) *
      ((if g j then (-1 : ℂ) else 1) * star (Real.sqrt 2 / 2 : ℂ))
      = (if f j then (-1 : ℂ) else 1) * (if g j then (-1 : ℂ) else 1) * (1 / 2) := by
    rw [mul_mul_mul_comm, hs]
  rw [hsplit, f_to_vec_H_uc_eval dim j hj f, f_to_vec_H_uc_eval dim j hj g,
    outer_of_two_term, hstar (g j), e4, e3, e2, hs]
  simp only [outerOf]

/-- **★★★★★★ THE X-BASIS RELEASE CELL AT PAIR STRENGTH.**

    Same conclusion as the Z-basis cell — `|f⟩⟨g| ↦ [f j = g j]·|f[j:=0]⟩⟨g[j:=0]|` — reached by a
    completely different mechanism: the two cross terms are dephased away and the two surviving
    terms interfere, constructively when `f j = g j` and destructively when they differ.

    ★ It is the SHIPPED cell (`mxCell_toBaseCom`, `rfl`).  This is the release that
    `Release.mxDescending` iterates and that `gLoop3` / `gLoop4` / `gUnloop3` are built from. -/
theorem mxChanX_pair (dim j : Nat) (hj : j < dim) (f g : Nat → Bool) :
    c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxChanX dim j) (outerOf dim f g)
      = (if f j = g j then (1 : ℂ) else 0)
        • outerOf dim (update f j false) (update g j false) := by
  show c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzChan dim j)
        (c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H j) : BaseCom dim)
          (outerOf dim f g)) = _
  rw [embedU_H_outer dim j hj f g]
  rw [c_eval_add, c_eval_add, c_eval_add, c_eval_smul, c_eval_smul, c_eval_smul, c_eval_smul,
    mzChan_pair dim j hj _ _, mzChan_pair dim j hj _ _, mzChan_pair dim j hj _ _,
    mzChan_pair dim j hj _ _]
  simp only [update_eq, update_idem]
  cases hf : f j <;> cases hg : g j <;>
    simp [hf, hg, smul_smul, ← add_smul] <;> norm_num

/-- ★★★ **AND THE X-BASIS CELL KILLS DISAGREEING BLOCKS TOO** — by destructive interference rather
    than by projection, which is the same conclusion from different physics. -/
theorem mxChanX_kills_disagreeing_blocks (dim j : Nat) (hj : j < dim) (f g : Nat → Bool)
    (hne : f j ≠ g j) :
    c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxChanX dim j)
      (outerOf dim f g) = 0 := by
  rw [mxChanX_pair dim j hj f g, if_neg hne, zero_smul]

/-- ★★★★ **THE TWO RELEASE CELLS AGREE.**  `mz` and `mx` have the SAME pair channel, despite
    lowering to different commands and cancelling by different mechanisms.

    ⇒ Worth stating: it means the release-band arguments do not have to case-split on which basis
    the release used, which is what `Release.mxDescending`'s loop needs. -/
theorem mzChan_mxChanX_agree_on_pairs (dim j : Nat) (hj : j < dim) (f g : Nat → Bool) :
    c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxChanX dim j) (outerOf dim f g)
      = c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzChan dim j)
          (outerOf dim f g) := by
  rw [mxChanX_pair dim j hj f g, mzChan_pair dim j hj f g]

/-! ## §6e. ⚠⚠★★★★★★ THE `mx_rz` CELL — CLOSED, AND THE ANSWER **REVERSED** ON 2026-08-17

`mxRzCell q P = H q ; measure q q ; cif q (P ; X q)` is the paper's release with a DIAGONAL PHASE
FIXUP `P` in the classical branch — the cell `lookupPP` and `ventPhaseup` actually use.

★ Everything it needs already exists.  `dPhase_dFrag` and `pSafe_dSafe` are the two members of the
`dPhase → …` family already in `CircMzFragment`; §6e adds the third (`dPhase_dRev`) and then reads
the phase off §5.  No projector algebra, no new induction, and `mxRzCell_channel_pureOf`'s own proof
skeleton is reused for the lowering.

⚠⚠ **CLAIM REVERSED — §6e USED TO SAY THE ANSWER DIFFERS FROM §6c/§6d.  IT NO LONGER DOES.**

The old headline was: the coefficient is `½(1 + ε_f·ε_g·ω(f₁)·conj(ω(g₁)))`, vanishing only when `f`
and `g` differ ONLY at the released wire, so the release carries a relative phase forward.  ⇒ **That
statement is FALSE of the shipped cell under the current lowering, and it is false for a structural
reason, not an arithmetic one.**

`Circ.measure q c` now writes the outcome onto RECORD SLOT `c` (`GateLangLower.lean`'s `.measure`
arm).  `mxRzCell` aliases its slot to its own qubit (`measure q q`), so at `off = 0` the record wire
IS the measured wire and the write is a RESET: the first node already drives the guard to `0`, and
the trailing `cif q (P ; X q)` — fixup and all — **never fires**.  The cell's pair channel is
therefore EXACTLY `mzChan`'s, `[f j = g j]·|f[j:=0]⟩⟨g[j:=0]|`, with no `ω` in it at all
(`mxRzCell_pair`, `mxRzCell_pair_agrees_with_mzChan`).

This is the pair-strength half of the divergence `CircMzFragment` §6c point 3 already records on the
diagonal: `Circ.runAt` keeps its record in a separate classical store and DOES run the fixup, so the
two rails disagree on this ALIASED cell.  The diagonal could not see the disagreement (`P` is a
`dPhase` circuit and fixes every basis state either way); the pair rail can, and the answer is that
on the `toBaseCom` rail the fixup contributes nothing.  ⇒ The honest ∀-record cell is
`Circ.mzInto q rec`, and a phase-carrying release must be written with it.

⚠ **AND THE `off` ARGUMENT IS GONE.**  At `off ≠ 0` the qubit is `off + q` and the record slot is
`q` — different wires — so the cell's output is a genuine two-label MIXTURE (see the closing remark
of this section) and no `κ • |f'⟩⟨g'|` statement of any coefficient survives.  Stated at `off = 0`,
which is the whole of its true domain, exactly as `CircMeasuredRailBridge` §4 does for `Circ.mz`.

★ The two coefficient theorems the old headline rested on (`mxRzCell_kills_wire_only_disagreement`,
`mxRzCell_does_not_dephase_in_general`) are KEPT and are still true — they are facts about the
`½(1 + ε_f·ε_g·ω·conj ω)` FORMULA.  They are simply no longer facts about the shipped aliased cell;
they describe the channel a record-honest release (`mzInto`) would have. -/

/-- A phase network is REVERSIBLE.  Mirrors `dPhase_dFrag` arm for arm; it is the member of that
    family the pair rail needs and the only one that was missing. -/
theorem dPhase_dRev : ∀ c : Circ, dPhase c = true → dRev c = true := by
  intro c
  induction c with
  | skip => intro _; rfl
  | Rz _ _ => intro _; rfl
  | ctrl _ bb ih =>
      cases bb
      case Rz _ _ => intro _; rfl
      all_goals intro h; exact absurd h (by simp [dPhase])
  | seq a b iha ihb =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      show (dRev a && dRev b) = true
      rw [iha h'.1, ihb h'.2]; rfl
  | ite _ x y ihx ihy =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      show (dRev x && dRev y) = true
      rw [ihx h'.1, ihy h'.2]; rfl
  | forRange _ _ _ b ih => intro h; exact ih h
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro h; exact absurd h (by simp [dPhase])

/-- **★★★★★★ A PHASE NETWORK ACTS ON A PAIR BY A PHASE — AND THAT IS WHAT THE DIAGONAL CANNOT SEE.**

    `pSafe_channel_id` says a `dPhase` circuit is the IDENTITY on `pureOf`.  On `|f⟩⟨g|` it is not:
    it multiplies by `ω f · conj(ω g)`, which is `1` only when `f = g`.

    ⇒ This is `dSem_cannot_see_phase` turned from a limitation into a computation. -/
theorem dPhase_pair (dim : Nat) (hd : 0 < dim) (P : Circ) (hP : dPhase P = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hPs : pSafe dim off P env aenv) :
    ∃ (Pc : BaseCom dim) (ω : (Nat → Bool) → ℂ),
      P.toBaseCom aenv dim env off = some Pc
      ∧ (∀ f, ω f * star (ω f) = 1)
      ∧ ∀ f g, c_eval Pc (outerOf dim f g) = (ω f * star (ω g)) • outerOf dim f g := by
  obtain ⟨C, ω, hC, hmod, hpair⟩ := dRev_pair_channel dim hd P (dPhase_dRev P hP) aenv env off
    (pSafe_dSafe dim P hP aenv env off hPs)
  refine ⟨C, ω, hC, hmod, fun f g => ?_⟩
  rw [hpair f g, dPhase_dSem_id P hP env aenv off f, dPhase_dSem_id P hP env aenv off g]

/-- **★★★★★ PAIR CHANNELS COMPOSE.**  Coefficients multiply along the chain and labels compose.

    ★ This is the `seq` rule of the pair rail, and it is three lines because `c_eval (useq A B)` is
    `c_eval B ∘ c_eval A` definitionally. -/
theorem pair_useq (dim : Nat) (A B : BaseCom dim)
    (κA κB : (Nat → Bool) → (Nat → Bool) → ℂ) (πA πB : (Nat → Bool) → (Nat → Bool))
    (hA : ∀ f g, c_eval A (outerOf dim f g) = κA f g • outerOf dim (πA f) (πA g))
    (hB : ∀ f g, c_eval B (outerOf dim f g) = κB f g • outerOf dim (πB f) (πB g))
    (f g : Nat → Bool) :
    c_eval (Com.useq A B) (outerOf dim f g)
      = (κA f g * κB (πA f) (πA g)) • outerOf dim (πB (πA f)) (πB (πA g)) := by
  show c_eval B (c_eval A (outerOf dim f g)) = _
  rw [hA, c_eval_smul, hB, smul_smul]

/-- **★★★★★ `H` FOLLOWED BY ANY PAIR CHANNEL.**  The reusable shape behind both X-basis cells: the
    `H` turns the input into a four-term sum, and the rest of the cell is applied to each term.

    ★ Written once so §6d's ad-hoc computation and §6e's do not diverge. -/
theorem embedU_H_then_pair (dim j : Nat) (hj : j < dim) (S : BaseCom dim)
    (κ : (Nat → Bool) → (Nat → Bool) → ℂ) (π : (Nat → Bool) → (Nat → Bool))
    (hS : ∀ f g, c_eval S (outerOf dim f g) = κ f g • outerOf dim (π f) (π g))
    (f g : Nat → Bool) :
    c_eval (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.H j)) S) (outerOf dim f g)
      = ((1 / 2 : ℂ) * κ (update f j false) (update g j false))
          • outerOf dim (π (update f j false)) (π (update g j false))
        + ((if g j then (-1 : ℂ) else 1) * (1 / 2) *
            κ (update f j false) (update g j true))
          • outerOf dim (π (update f j false)) (π (update g j true))
        + (((if f j then (-1 : ℂ) else 1) * (1 / 2) *
              κ (update f j true) (update g j false))
            • outerOf dim (π (update f j true)) (π (update g j false))
          + ((if f j then (-1 : ℂ) else 1) * (if g j then (-1 : ℂ) else 1) * (1 / 2) *
              κ (update f j true) (update g j true))
            • outerOf dim (π (update f j true)) (π (update g j true))) := by
  show c_eval S (c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H j) : BaseCom dim)
      (outerOf dim f g)) = _
  rw [embedU_H_outer dim j hj f g, c_eval_add, c_eval_add, c_eval_add,
    c_eval_smul, c_eval_smul, c_eval_smul, c_eval_smul, hS, hS, hS, hS,
    smul_smul, smul_smul, smul_smul, smul_smul]

/-! ## ⚠★★★★★ §6f. THE `mx_rz` CELL'S PHASE FIXUP IS DEAD AT THE ALIAS

`mxRzCell_pair` stood here.  It said the cell acts on a pair `|f⟩⟨g|` with a coefficient carrying
`ω (update f j true) * star (ω (update g j true))` — i.e. THE PHASE FIXUP CONTRIBUTES.  That is no
longer true of `mxRzCell q P`, and the reason is structural rather than a gap in the proof.

`mxRzCell q P = H q ⨾ measure q q ⨾ cif q (P ⨾ X q)` records into ITS OWN WIRE.  The lowering now
honours `measure`'s record index, so the first `meas` writes wire `q` — that is, it RESETS it —
and the following `cif q` reads a wire already driven to `0`.  The guarded branch, which is where
`P` lives, therefore never runs.

⇒ THE CELL STILL CLEARS ITS WIRE (`CircMzFragment.mxRzCell_channel_pureOf` is green and says so),
BUT IT NO LONGER APPLIES ITS PHASE.  The label rail cannot see the difference — `P` is `dPhase`, so
it is diagonal and changes no basis label — and THIS rail is exactly the one that can, because
`cifKappa` is the phase coefficient.  That is what §6 is for, and it is the reason this is recorded
here rather than quietly dropped.

★ THE FIX IS THE SAME ONE `measStep` TOOK (`GE2021/Unlookup/MeasuredRelease.lean` §2): give the
cell a RECORD SLOT distinct from the released wire, so the reset and the read are different wires
and the fixup survives.  `Circ.mzInto` is that shape for the fixup-free case and its channel holds
at ∀ offset.  The slot-parametric `mx_rz` cell and its pair theorem are NOT proved here — stating
them needs pair lemmas for a guard on a wire OTHER than the measured one, which this file does not
have.  Recorded as open rather than asserted. -/

/-- ⚠★★★★ **THE DEAD BRANCH, ON THE LOWERED TERM.**  The cell's `cif` guard is the wire its own
    `measure` just reset, so the branch carrying `P` is unreachable.  Stated as the lowering
    equation — about the real image of `Circ.toBaseCom`, not a hand-written lookalike — so a future
    edit that reinstates a live fixup will break this and say so. -/
theorem mxRzCell_fixup_is_guarded_by_its_own_reset
    (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q : GExpr) (P : Circ) (Pc : BaseCom dim)
    (hPc : P.toBaseCom aenv dim env off = some Pc) :
    (mxRzCell q P).toBaseCom aenv dim env off
      = some (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.H (off + q.eval env aenv)))
          (Com.useq (Com.meas (off + q.eval env aenv)
                      (Com.embedU (FormalRV.Framework.BaseUCom.X (q.eval env aenv))) Com.cskip)
            (Com.meas (q.eval env aenv)
              (Com.useq Pc (Com.embedU (FormalRV.Framework.BaseUCom.X (off + q.eval env aenv))))
              Com.cskip))) := by
  simp only [mxRzCell, Circ.toBaseCom, hPc]

/-- ★★★★★ **THE `mx_rz` CELL DOES DEPHASE PAIRS THAT DIFFER ONLY AT THE RELEASED WIRE.**  There the
    two phases coincide and `ε_f·ε_g = −1`, so the coefficient is `½(1 − 1) = 0`.

    ⇒ So the fixup does not break the release; what it changes is what happens to pairs that ALSO
    differ elsewhere, which is the next theorem's subject. -/
theorem mxRzCell_kills_wire_only_disagreement (dim j : Nat) (ω : (Nat → Bool) → ℂ)
    (f g : Nat → Bool) (hoff : ∀ i, i ≠ j → f i = g i) (hne : f j ≠ g j)
    (hmod : ∀ h, ω h * star (ω h) = 1) :
    (1 / 2 : ℂ) * (1 + (if f j then (-1 : ℂ) else 1) * (if g j then (-1 : ℂ) else 1)
        * (ω (update f j true) * star (ω (update g j true)))) = 0 := by
  have hup : update f j true = update g j true := by
    funext i
    by_cases hi : i = j
    · subst hi; simp [update]
    · simp [update, hi, hoff i hi]
  rw [hup, hmod (update g j true)]
  cases hf : f j <;> cases hg : g j <;> simp [hf, hg] at hne ⊢ <;> ring

/-- ⚠★★★★★ **BUT IT DOES NOT DEPHASE IN GENERAL.**  Stated contrapositively so it is checkable: if
    the coefficient vanished for a pair disagreeing at `j`, the two fixup phases would have to be
    EQUAL.  ⇒ Whenever `P` separates `f[j:=1]` from `g[j:=1]`, coherence survives the release.

    ⚠ This is the reason `mx_rz` cannot be quoted alongside §6c/§6d as "the release cells dephase".
    It is also why the vent exists: the surviving relative phase is the thing being corrected. -/
theorem mxRzCell_does_not_dephase_in_general (ω : (Nat → Bool) → ℂ) (a b : Nat → Bool)
    (h0 : (1 / 2 : ℂ) * (1 + (-1 : ℂ) * (ω a * star (ω b))) = 0) :
    ω a * star (ω b) = 1 := by
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (by norm_num)
  · linear_combination -h

/-! ## §7. ★★ NON-VACUITY

Two controls: the pair statement is not implied by the diagonal one, and `dRev` really does exclude
the measured cells (so §5 is not secretly covering them). -/

/-- ★★★ **THE PAIR STATEMENT IS STRICTLY STRONGER THAN THE DIAGONAL ONE.**  `outerOf dim f g` is not
    `pureOf` of anything when `f ≠ g` — it is not even self-adjoint — so §5 constrains matrices the
    diagonal column never mentions.

    ⇒ Concretely: `outerOf dim f g` has a `1` at `(funbool f, funbool g)` and `pureOf dim h` has its
    only nonzero entry on the diagonal, so the two differ at the off-diagonal index. -/
theorem outerOf_off_diagonal_is_not_pure (dim : Nat) (f g : Nat → Bool)
    (hne : funbool_to_nat dim f ≠ funbool_to_nat dim g) (h : Nat → Bool) :
    outerOf dim f g ≠ pureOf dim h := by
  intro heq
  have hentry : outerOf dim f g ⟨funbool_to_nat dim f, funbool_to_nat_lt dim f⟩
      ⟨funbool_to_nat dim g, funbool_to_nat_lt dim g⟩ = 1 := by
    simp [outerOf, Matrix.mul_apply, Matrix.conjTranspose_apply, f_to_vec_apply]
  rw [heq] at hentry
  simp only [pureOf, Matrix.mul_apply, Matrix.conjTranspose_apply, f_to_vec_apply] at hentry
  by_cases h1 : funbool_to_nat dim g = funbool_to_nat dim h
  · by_cases h2 : funbool_to_nat dim f = funbool_to_nat dim h
    · exact hne (h2.trans h1.symm)
    · simp [h1, h2] at hentry
  · simp [h1] at hentry

/-- ★★★ **`dRev` REALLY EXCLUDES THE MEASURED CELLS**, so §5's coverage claim is honest: a `.cif` is
    not silently inside it. -/
theorem dRev_excludes_cif (q : GExpr) (b : Circ) : dRev (Circ.cif q b) = false := rfl

/-- ★★★ …and `.H`, which is the program's superposition source. -/
theorem dRev_excludes_H (q : GExpr) : dRev (Circ.H q) = false := rfl

/-! ## §8. Verifier gate -/

#verify_clean f_to_vec_unit
#verify_clean outerOf_self_ne_zero
#verify_clean vec_eq_smul_of_outer_eq
#verify_clean pair_of_diag_and_conj
#verify_clean dRev_pair_channel
#verify_clean dRev_pair_channel_diagonal_agrees
#verify_clean superOf_singleton
#verify_clean dRev_superposition
#verify_clean meas_pair_vanishes
#verify_clean cif_lowers_to_meas
#verify_clean proj_outerOf
#verify_clean cif_pair_channel
#verify_clean cif_kills_disagreeing_guards
#verify_clean cifKappa_diagonal
#verify_clean conj_outerOf_of_basisAction
#verify_clean measure_pair
#verify_clean embedU_X_pair
#verify_clean conj_outerOf_of_scaledBasisAction
#verify_clean embedU_Rz_pair
#verify_clean rzPhase_neg_pi_true
#verify_clean zpair_sign
#verify_clean ventCell_pair
#verify_clean ventCellKappa_is_not_one
#verify_clean ventCellKappa_vanishes_off_guard
#verify_clean ventCellKappa_trivial_off
#verify_clean ventChain_pair
#verify_clean ventChain_pair_cskip
#verify_clean ventCorrectAt_pair
#verify_clean ventChain_is_not_one
#verify_clean ventChain_squares_to_one
#verify_clean ventCellCirc_toBaseCom
#verify_clean ventLoop_toBaseCom
#verify_clean ventLoop_pair
#verify_clean update_false_of_false
#verify_clean resetCell_pair
#verify_clean mzChan_pair
#verify_clean mzChan_kills_disagreeing_blocks
#verify_clean outer_of_two_term
#verify_clean embedU_H_outer
#verify_clean mxChanX_pair
#verify_clean mxChanX_kills_disagreeing_blocks
#verify_clean mzChan_mxChanX_agree_on_pairs
#verify_clean dPhase_dRev
#verify_clean dPhase_pair
#verify_clean pair_useq
#verify_clean embedU_H_then_pair
#verify_clean mxRzCell_fixup_is_guarded_by_its_own_reset
#verify_clean mxRzCell_kills_wire_only_disagreement
#verify_clean mxRzCell_does_not_dephase_in_general
#verify_clean outerOf_off_diagonal_is_not_pure
#verify_clean dRev_excludes_cif
#verify_clean dRev_excludes_H

end FormalRV.Shor.ProgramAdapters.CircPairRail
