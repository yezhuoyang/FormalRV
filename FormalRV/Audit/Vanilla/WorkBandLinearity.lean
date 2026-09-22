/-
  **`ShorWorkClean` (`shor` GOAL 2) — THE SUPERPOSITION OBSTRUCTION, DISSOLVED.**

  ⚠⚠⚠ **THIS DOES NOT CLOSE THE `shor` ROW.**  Every theorem below that reaches band 2 carries
  `OuterRelabel dim C g` as a HYPOTHESIS, and nothing here proves it for the actual
  controlled-modmult loop. No name here ends in `_correct`; `survey_basis_rows.py` keys rows on that
  stem and never inspects hypotheses.

  ## ★★★★★★ THE HANDOFF'S DIAGNOSIS OF THIS GOAL WAS WRONG, AND THIS IS THE REFUTATION

  The standing account was: *"it needs the modular-exponentiation `< N` invariant carried across the
  whole `nparH` superposition — `modMulMCP_channel` is `pureOf → pureOf` only and NOTHING COMPOSES IT
  OVER A SUPERPOSITION."*  That reads as a missing Σ-linearity theory.  It is not.

  **`ShorWorkClean` is a `ZeroAt` claim, and `ZeroAt dim q ρ` is `proj q dim false * ρ = ρ` —
  ONE-SIDED and LINEAR.  The superposition never has to be reassembled.**  The load-bearing
  asymmetry is `zeroAt_outer`: it needs `u q = false` about the LEFT label of `|u⟩⟨v|` and NOTHING
  about `v`, so the `2^m × 2^m` off-diagonal cross terms of the `nparH` superposition cost ZERO
  hypotheses.  ⇒ "carry `u < N` across the superposition" collapses to
  "∀ x in the support, `g (F x) q = false`" — a PER-BASIS-STATE obligation, which is exactly the
  shape `modmult_MCP_gate_apply_encode` already speaks in (its `x < N` guard is already in its
  statement).

  ★ `zeroAt_of_perm_on_support` is verbatim the lemma `ProgramRow.lean` §13c calls missing. §13c
  proposed a projector STRICTLY STRONGER than `ZeroAt`; that is not needed — an explicit
  Σ-decomposition IS the support witness.

  ## AND THE `nparH` HALF IS DISCHARGED, NOT REDUCED
  `Ex1.bandMat_on_zeros` proves `H^{⊗n}|0…0⟩ = 2^{-n/2}Σ_x|x⟩` but only on `zeroKet`, which is NOT
  `shor`'s input (`assumes` puts `|rev(bits,1)⟩` on `q[m, m+bits)`).  `bandMat_on_bg` generalises
  that induction to an arbitrary BACKGROUND, and §B pins the corpus's `nparH` CALL — not the body —
  to `hBandCom dim 0 m` over `shGadgets`.  ⚠ `Ex1.hLayer_lowers` does NOT apply to a call:
  `elab_call_idM` substitutes arguments as `GExpr.lit`s.

  ## ⚠ WHAT IS *NOT* ESTABLISHED, STATED PLAINLY
  `OuterRelabel dim C_loop g` for the real loop. That is §13c's (G2-1) (`Com.control?` has no
  semantics) plus (G2-2) (`.embed` has no `c_eval` transport). Also open: the per-`x` modexp
  induction itself. ★ But `OuterRelabel` is a BETTER target than the diagonal `pureOf` form,
  because it is CLOSED UNDER `useq` (`outerRelabel_useq`) — so the lift only has to be done ONCE,
  at the leaf.

  ## THE TWO CONTROLS (why these rules are not vacuous)
  * `hg_is_load_bearing` — a 4-way conjunction where `hpre` HOLDS, `hrel` HOLDS, `hg` FAILS, and the
    conclusion is FALSE. So the per-basis-state obligation carries the whole rule.
  * `antivacuity` — fires the rule at a GENUINE 2-element support with amplitudes left UNIVERSALLY
    QUANTIFIED (not secretly α = 0) and real off-diagonals present.

  No `sorry`, no `axiom`, no `native_decide`, no `decide`.
-/
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Audit.Vanilla.Proof
import FormalRV.Shor.CEvalSupportLift
import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.QParam.Ex1_ParallelH
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.QParamSpec.CorpusShorRow.WorkBand

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt zeroAt_add zeroAt_pureOf)
open FormalRV.QParamSpec.BasisRail (gateCom)
open FormalRV.QParam.Ex1
open FormalRV.Shor.Program.GateLang
open Matrix

/-! # §1  `ZeroAt` IS A LINEAR CONDITION

Four one-liners.  They are the entire reason the Σ obstruction evaporates. -/

/-- `ZeroAt` holds at `0`. -/
theorem zeroAt_zero (d q : Nat) : ZeroAt d q (0 : DensityMat d) := by
  unfold ZeroAt; exact Matrix.mul_zero _

/-- `ZeroAt` is closed under `•`.  (`zeroAt_add` — closure under `+` — is already in `Grover`.) -/
theorem zeroAt_smul {d q : Nat} (k : ℂ) (ρ : DensityMat d) (h : ZeroAt d q ρ) :
    ZeroAt d q (k • ρ) := by
  unfold ZeroAt at h ⊢; rw [Matrix.mul_smul, h]

/-- …hence under arbitrary FINITE sums. -/
theorem zeroAt_finset_sum {d q : Nat} {ι : Type*} (s : Finset ι) (g : ι → DensityMat d)
    (h : ∀ i ∈ s, ZeroAt d q (g i)) : ZeroAt d q (∑ i ∈ s, g i) :=
  Finset.sum_induction g (ZeroAt d q) (fun a b => zeroAt_add d q a b) (zeroAt_zero d q) h

/-- ★★★★★ **THE ONE-SIDEDNESS.**  An OFF-DIAGONAL outer product `|u⟩⟨v|` is `ZeroAt q` as soon as
    the LEFT label `u` has wire `q` at `0`.  **Nothing is assumed about `v`.**  This is the whole
    reason the cross terms of the `nparH` superposition cost nothing. -/
theorem zeroAt_outer (dim q : Nat) (hq : q < dim) (u v : Nat → Bool) (hu : u q = false) :
    ZeroAt dim q (f_to_vec dim u * (f_to_vec dim v)ᴴ) := by
  unfold ZeroAt
  rw [← Matrix.mul_assoc, proj_false_on_f_to_vec dim q hq u, hu]
  simp only [Bool.false_eq_true, if_false]

/-! # §2  ★★★★★★ **THE LIFT** — the lemma the gap asked for

If a channel `C` sends every basis PAIR drawn from a finite support to a `ZeroAt q` operator, then
it sends the WHOLE pure superposition over that support to a `ZeroAt q` operator.  Superoperator
linearity only; no positivity, no normalisation, arbitrary complex amplitudes `α`. -/

/-- ★ the MIXED form: any operator written on the support's basis pairs — no purity, no
    normalisation, arbitrary coefficient matrix `c`. -/
theorem zeroAt_c_eval_of_support_mix {dim q : Nat} {ι : Type*}
    (C : BaseCom dim) (s : Finset ι) (c : ι → ι → ℂ) (F : ι → (Nat → Bool))
    (h : ∀ i ∈ s, ∀ j ∈ s,
      ZeroAt dim q (c_eval C (f_to_vec dim (F i) * (f_to_vec dim (F j))ᴴ))) :
    ZeroAt dim q (c_eval C
      (∑ i ∈ s, ∑ j ∈ s, c i j • (f_to_vec dim (F i) * (f_to_vec dim (F j))ᴴ))) := by
  rw [c_eval_finset_sum]
  refine zeroAt_finset_sum _ _ (fun i hi => ?_)
  rw [c_eval_finset_sum]
  refine zeroAt_finset_sum _ _ (fun j hj => ?_)
  rw [c_eval_smul]
  exact zeroAt_smul _ _ (h i hi j hj)

/-- …and the PURE form, which is the one the `nparH` prefix hands over. -/
theorem zeroAt_c_eval_of_pair_support {dim q : Nat} {ι : Type*}
    (C : BaseCom dim) (s : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool))
    (h : ∀ i ∈ s, ∀ j ∈ s,
      ZeroAt dim q (c_eval C (f_to_vec dim (F i) * (f_to_vec dim (F j))ᴴ))) :
    ZeroAt dim q (c_eval C ((∑ i ∈ s, α i • f_to_vec dim (F i))
      * (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ)) := by
  rw [FormalRV.Shor.CEvalSupportLift.outer_sum_expand s α (fun i => f_to_vec dim (F i))]
  exact zeroAt_c_eval_of_support_mix C s (fun i j => α i * star (α j)) F h

/-! # §3  `OuterRelabel` — the off-diagonal companion of `c_eval_gateCom`

`c_eval_gateCom` (`Corpus/Rail.lean:2199`) is DIAGONAL: it only speaks about `pureOf dim f`.  The
Σ lift needs the pairs, so this is the predicate that composes.  ★ It is NOT new mathematics — the
leaf is `MeasuredStageCoherence.embedU_toUCom_outer`, which already existed; what was missing is
that it was never lifted to `gateCom` / `Com.useq`, i.e. never made composable. -/

def OuterRelabel (dim : Nat) (C : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∀ f f' : Nat → Bool, c_eval C (f_to_vec dim f * (f_to_vec dim f')ᴴ)
      = f_to_vec dim (g f) * (f_to_vec dim (g f'))ᴴ

theorem outerRelabel_cskip {dim : Nat} : OuterRelabel dim Com.cskip id := fun _ _ => rfl

theorem outerRelabel_useq {dim : Nat} (C1 C2 : BaseCom dim) (g1 g2 : (Nat → Bool) → (Nat → Bool))
    (h1 : OuterRelabel dim C1 g1) (h2 : OuterRelabel dim C2 g2) :
    OuterRelabel dim (Com.useq C1 C2) (fun f => g2 (g1 f)) := by
  intro f f'
  rw [c_eval_useq, h1, h2]

theorem outerRelabel_embedU_gate {dim : Nat} (g : Gate) (hwt : Gate.WellTyped dim g) :
    OuterRelabel dim (Com.embedU (Gate.toUCom dim g)) (Gate.applyNat g) :=
  fun f f' => FormalRV.Shor.MeasuredStageCoherence.embedU_toUCom_outer dim g hwt f f'

/-- the three leaf shapes of `gateCom` are DEFEQ to `Com.embedU (Gate.toUCom …)`. -/
theorem gateCom_X_eq (dim q : Nat) :
    gateCom dim (Gate.X q) = Com.embedU (Gate.toUCom dim (Gate.X q)) := rfl
theorem gateCom_CX_eq (dim c t : Nat) :
    gateCom dim (Gate.CX c t) = Com.embedU (Gate.toUCom dim (Gate.CX c t)) := rfl
theorem gateCom_CCX_eq (dim a b c : Nat) :
    gateCom dim (Gate.CCX a b c) = Com.embedU (Gate.toUCom dim (Gate.CCX a b c)) := rfl

/-- ★★★★★ **A WELL-TYPED `Gate` TREE RELABELS THE OFF-DIAGONALS TOO.**  The exact off-diagonal
    twin of `BasisRail.c_eval_gateCom`, by the same four-leaf induction.  ⇒ every
    `Gate.applyNat` theorem in `FormalRV/Arithmetic/` is now a statement about basis PAIRS, which
    is what a superposition needs. -/
theorem outerRelabel_gateCom {dim : Nat} : ∀ (g : Gate), Gate.WellTyped dim g →
    OuterRelabel dim (gateCom dim g) (Gate.applyNat g) := by
  intro g
  induction g with
  | I => intro _ f f'; rfl
  | X q => intro h f f'; rw [gateCom_X_eq]; exact outerRelabel_embedU_gate (Gate.X q) h f f'
  | CX c t => intro h f f'; rw [gateCom_CX_eq]; exact outerRelabel_embedU_gate (Gate.CX c t) h f f'
  | CCX a b c =>
      intro h f f'; rw [gateCom_CCX_eq]; exact outerRelabel_embedU_gate (Gate.CCX a b c) h f f'
  | seq g1 g2 ih1 ih2 =>
      intro h f f'
      obtain ⟨h1, h2⟩ := h
      exact outerRelabel_useq _ _ _ _ (ih1 h1) (ih2 h2) f f'

/-! ## §3b ★★★★★★ **THE SUPERPOSITION GOES THROUGH THE RELABEL — (G2-3), AND IT IS FREE**

⚠⚠ `ProgramRow` §13c records (G2-3) as *"`pureOf`-strength does not reach the `nparH`
superposition … a new lemma is needed"*, and estimates it needs a projector strictly stronger than
`ZeroAt`.  **That estimate was about the `ZeroAt` route.**  `OuterRelabel` is stated on ALL PAIRS
`|f⟩⟨f'|`, not just the diagonal, and `c_eval` is linear — so a superposition crosses a relabel by
bilinearity alone, with no new invariant and no projector calculus.

★ This is the general statement §4's `zeroAt_of_prefix_super_perm` only ever used one CONSEQUENCE
of (that one wire reads `false`).  Here the whole output state is named, which is what a `outcomes`
Born read needs and what a `ZeroAt` cannot give. -/

theorem outerRelabel_carries_a_superposition {dim : Nat} {ι : Type*}
    (C : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool)) (h : OuterRelabel dim C g)
    (s : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    c_eval C ((∑ i ∈ s, α i • f_to_vec dim (F i)) * (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (g (F i)))
          * (∑ j ∈ s, α j • f_to_vec dim (g (F j)))ᴴ := by
  rw [FormalRV.Shor.CEvalSupportLift.outer_sum_expand s α (fun i => f_to_vec dim (F i)),
      FormalRV.Shor.CEvalSupportLift.outer_sum_expand s α (fun i => f_to_vec dim (g (F i)))]
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [c_eval_smul, h (F i) (F j)]

/-- ★★ **AND IT COMPOSES ALONG THE LOOP.**  `outerRelabel_useq` chains the per-trip relabels, so
    the whole controlled-modexp loop carries the `nparH` superposition in one step — the trip count
    stays symbolic and no unrolling happens. -/
theorem outerRelabel_carries_a_superposition_useq {dim : Nat} {ι : Type*}
    (C1 C2 : BaseCom dim) (g1 g2 : (Nat → Bool) → (Nat → Bool))
    (h1 : OuterRelabel dim C1 g1) (h2 : OuterRelabel dim C2 g2)
    (s : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    c_eval (Com.useq C1 C2)
        ((∑ i ∈ s, α i • f_to_vec dim (F i)) * (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (g2 (g1 (F i))))
          * (∑ j ∈ s, α j • f_to_vec dim (g2 (g1 (F j))))ᴴ :=
  outerRelabel_carries_a_superposition (Com.useq C1 C2) _ (outerRelabel_useq C1 C2 g1 g2 h1 h2)
    s α F

/-! # §4  ★★★★★★ **THE COLLAPSE** -/

/-- the general form: a prefix `C1` that MAKES the superposition, a body `C2` that is required only
    to be `ZeroAt q` on each basis PAIR of the support. -/
theorem zeroAt_of_prefix_super {dim q : Nat} {ι : Type*}
    (C1 C2 : BaseCom dim) (ρ0 : DensityMat dim) (s : Finset ι) (α : ι → ℂ)
    (F : ι → (Nat → Bool))
    (hpre : c_eval C1 ρ0
      = (∑ i ∈ s, α i • f_to_vec dim (F i)) * (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ)
    (hpair : ∀ i ∈ s, ∀ j ∈ s,
      ZeroAt dim q (c_eval C2 (f_to_vec dim (F i) * (f_to_vec dim (F j))ᴴ))) :
    ZeroAt dim q (c_eval (Com.useq C1 C2) ρ0) := by
  rw [c_eval_useq, hpre]
  exact zeroAt_c_eval_of_pair_support C2 s α F hpair

/-- ★★★★★★ **THE STATEMENT THAT KILLS THE OBSTRUCTION.**  The body's obligation is now
    `∀ i ∈ s, g (F i) q = false` — a claim about ONE basis state at a time.  `Σ_x` has vanished
    from the hypothesis list. -/
theorem zeroAt_of_prefix_super_perm {dim q : Nat} {ι : Type*} (hq : q < dim)
    (C1 C2 : BaseCom dim) (ρ0 : DensityMat dim) (s : Finset ι) (α : ι → ℂ)
    (F : ι → (Nat → Bool)) (g : (Nat → Bool) → (Nat → Bool))
    (hpre : c_eval C1 ρ0
      = (∑ i ∈ s, α i • f_to_vec dim (F i)) * (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ)
    (hrel : OuterRelabel dim C2 g)
    (hg : ∀ i ∈ s, g (F i) q = false) :
    ZeroAt dim q (c_eval (Com.useq C1 C2) ρ0) :=
  zeroAt_of_prefix_super C1 C2 ρ0 s α F hpre
    (fun i hi j _ => by rw [hrel]; exact zeroAt_outer dim q hq _ _ (hg i hi))

/-- …and the same with the body given as a WELL-TYPED `Gate` (the shape every `FormalRV/Arithmetic/`
    correctness theorem produces). -/
theorem zeroAt_of_prefix_super_gate {dim q : Nat} {ι : Type*} (hq : q < dim)
    (C1 : BaseCom dim) (ρ0 : DensityMat dim) (s : Finset ι) (α : ι → ℂ)
    (F : ι → (Nat → Bool)) (G : Gate) (hwt : Gate.WellTyped dim G)
    (hpre : c_eval C1 ρ0
      = (∑ i ∈ s, α i • f_to_vec dim (F i)) * (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ)
    (hg : ∀ i ∈ s, Gate.applyNat G (F i) q = false) :
    ZeroAt dim q (c_eval (Com.useq C1 (gateCom dim G)) ρ0) :=
  zeroAt_of_prefix_super_perm hq C1 (gateCom dim G) ρ0 s α F (Gate.applyNat G) hpre
    (outerRelabel_gateCom G hwt) hg

/-! # §5  THE THREE-STAGE FORM — `prefix ⨾ body ⨾ tail`

`shProgTerm` is `nparH ⨾ (loop ⨾ (qftInv ⨾ measurePhase))`, RIGHT-associated.  The tail
(`qftInv ⨾ measurePhase`) never touches the work band, so it only has to PRESERVE `ZeroAt` — which
is exactly what the row's existing `KZ` calculus (`kz_qftInv_call`, `kz_measurePhase_call`)
delivers.  ⚠ the tail hypothesis is deliberately the `∀ ρ` preservation form, because that is the
shape `KZ` unfolds to. -/

theorem zeroAt_useq3_of_prefix_super_perm {dim q : Nat} {ι : Type*} (hq : q < dim)
    (C1 C2 C3 : BaseCom dim) (ρ0 : DensityMat dim) (s : Finset ι) (α : ι → ℂ)
    (F : ι → (Nat → Bool)) (g : (Nat → Bool) → (Nat → Bool))
    (hpre : c_eval C1 ρ0
      = (∑ i ∈ s, α i • f_to_vec dim (F i)) * (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ)
    (hrel : OuterRelabel dim C2 g)
    (hg : ∀ i ∈ s, g (F i) q = false)
    (htail : ∀ ρ : DensityMat dim, ZeroAt dim q ρ → ZeroAt dim q (c_eval C3 ρ)) :
    ZeroAt dim q (c_eval (Com.useq C1 (Com.useq C2 C3)) ρ0) := by
  show ZeroAt dim q (c_eval C3 (c_eval C2 (c_eval C1 ρ0)))
  exact htail _ (zeroAt_of_prefix_super_perm hq C1 C2 ρ0 s α F g hpre hrel hg)

/-! # §6  ⚠⚠ ANTI-VACUITY — the rule fires at a GENUINE two-element support

`dim = 2`, `q = 1`, support `{F 0, F 1}` with `F 0 ≠ F 1` (they differ at wire `0`), amplitudes
`α` LEFT UNIVERSALLY QUANTIFIED (so the instance is not secretly the `α = 0` one), and a body that
is a REAL relabel: `X 1` flips wire `1` from `true` to `false` on BOTH support states.  The
off-diagonal pairs `|G 0⟩⟨G 1|`, `|G 1⟩⟨G 0|` are genuinely present in the density and genuinely
covered — that is what §1's one-sidedness buys. -/

def avF : Fin 2 → (Nat → Bool) := fun i k => if k = 1 then true else decide (i = 1)

theorem avF_distinct : avF 0 ≠ avF 1 := by
  intro h
  have := congrFun h 0
  simp [avF] at this

theorem avF_wire1 (i : Fin 2) : avF i 1 = true := by simp [avF]

theorem av_gate_clears (i : Fin 2) : Gate.applyNat (Gate.X 1) (avF i) 1 = false := by
  show update (avF i) 1 (!(avF i 1)) 1 = false
  rw [avF_wire1 i]
  simp [update]

/-- ★ **THE MIXED-STATE / PERMUTATION FORM, VERBATIM AS `ProgramRow.lean` §13c (G2-3) ASKS FOR IT.**
    That section says: *"a new lemma is needed: `ZeroAt` is preserved by a basis PERMUTATION `π`
    provided `π f q = false` for every `f` in the support of `ρ`"*.  This is it, with "the support
    of `ρ`" spelled as an explicit basis-pair decomposition rather than as a projector — which is
    strictly easier to supply, because a superposition IS its own support witness. -/
theorem zeroAt_of_perm_on_support {dim q : Nat} {ι : Type*} (hq : q < dim)
    (C : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool)) (hrel : OuterRelabel dim C g)
    (s : Finset ι) (c : ι → ι → ℂ) (F : ι → (Nat → Bool))
    (hg : ∀ i ∈ s, g (F i) q = false) :
    ZeroAt dim q (c_eval C
      (∑ i ∈ s, ∑ j ∈ s, c i j • (f_to_vec dim (F i) * (f_to_vec dim (F j))ᴴ))) :=
  zeroAt_c_eval_of_support_mix C s c F
    (fun i hi j _ => by rw [hrel]; exact zeroAt_outer dim q hq _ _ (hg i hi))

theorem antivacuity (α : Fin 2 → ℂ) :
    ZeroAt 2 1
      (c_eval (Com.useq Com.cskip (gateCom 2 (Gate.X 1)))
        ((∑ i ∈ (Finset.univ : Finset (Fin 2)), α i • f_to_vec 2 (avF i))
          * (∑ j ∈ (Finset.univ : Finset (Fin 2)), α j • f_to_vec 2 (avF j))ᴴ)) :=
  zeroAt_of_prefix_super_gate (by omega) Com.cskip _ Finset.univ α avF (Gate.X 1)
    (show (1 : Nat) < 2 by omega) rfl (fun i _ => av_gate_clears i)

/-! # §6b  ⚠⚠⚠ **THE CONTROL — `hg` IS LOAD-BEARING, AND THE RULE IS NOT VACUOUSLY TRUE**

A rule that concluded `ZeroAt` from the other hypotheses ALONE would be worthless.  Below: a setting
where EVERY hypothesis of `zeroAt_of_prefix_super_perm` holds EXCEPT `hg`, and the conclusion is
**FALSE**.  ⇒ the per-basis-state obligation (R2) is doing all the work, exactly as claimed. -/

/-- `|u⟩⟨u|` is never the zero operator. -/
theorem outer_ne_zero (n : Nat) (f : Nat → Bool) :
    f_to_vec n f * (f_to_vec n f)ᴴ ≠ 0 := by
  intro h
  have hv : f_to_vec n f ⟨funbool_to_nat n f, funbool_to_nat_lt n f⟩ 0 = 1 := by
    rw [f_to_vec_apply]; simp
  have hone : (f_to_vec n f * (f_to_vec n f)ᴴ)
      ⟨funbool_to_nat n f, funbool_to_nat_lt n f⟩
      ⟨funbool_to_nat n f, funbool_to_nat_lt n f⟩ = 1 := by
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply, hv]
  rw [h] at hone
  simp at hone

/-- `ZeroAt` genuinely FAILS on a basis state whose wire `q` is `1`. -/
theorem not_zeroAt_outer_of_true (dim q : Nat) (hq : q < dim) (u : Nat → Bool) (hu : u q = true) :
    ¬ ZeroAt dim q (f_to_vec dim u * (f_to_vec dim u)ᴴ) := by
  intro h
  unfold ZeroAt at h
  rw [← Matrix.mul_assoc, proj_false_on_f_to_vec dim q hq u, hu, if_pos rfl,
      Matrix.zero_mul] at h
  exact outer_ne_zero dim u h.symm

/-- the control's one-element support: a single basis state with wire `1` SET. -/
def ctlF : Fin 1 → (Nat → Bool) := fun _ k => decide (k = 1)

theorem ctlF_wire1 (i : Fin 1) : ctlF i 1 = true := by simp [ctlF]

/-- ★★★ **THE CONTROL.**  `hpre` holds (by a real `Finset` computation), `hrel` holds (`Com.cskip`
    relabels by `id`), the wire is in range — and the conclusion is FALSE, because `hg` fails:
    `id (ctlF 0) 1 = true`. -/
theorem hg_is_load_bearing (dim : Nat) (hq : 1 < dim) :
    (c_eval Com.cskip (f_to_vec dim (ctlF 0) * (f_to_vec dim (ctlF 0))ᴴ)
        = (∑ i ∈ (Finset.univ : Finset (Fin 1)), (1 : ℂ) • f_to_vec dim (ctlF i))
          * (∑ j ∈ (Finset.univ : Finset (Fin 1)), (1 : ℂ) • f_to_vec dim (ctlF j))ᴴ)
      ∧ OuterRelabel dim Com.cskip id
      ∧ (¬ ∀ i ∈ (Finset.univ : Finset (Fin 1)), id (ctlF i) 1 = false)
      ∧ ¬ ZeroAt dim 1 (c_eval (Com.useq Com.cskip Com.cskip)
            (f_to_vec dim (ctlF 0) * (f_to_vec dim (ctlF 0))ᴴ)) := by
  refine ⟨?_, outerRelabel_cskip, ?_, ?_⟩
  · show f_to_vec dim (ctlF 0) * (f_to_vec dim (ctlF 0))ᴴ = _
    simp
  · intro h
    have := h 0 (Finset.mem_univ 0)
    rw [id, ctlF_wire1 0] at this
    exact Bool.noConfusion this
  · show ¬ ZeroAt dim 1 (f_to_vec dim (ctlF 0) * (f_to_vec dim (ctlF 0))ᴴ)
    exact not_zeroAt_outer_of_true dim 1 hq _ (ctlF_wire1 0)

/-! # §7  THE RESIDUAL GOAL, NAMED

What §4 leaves for the `shor` row is these two, and NOTHING else about superpositions:

  (R1) `ShorPrefixSuper` — `nparH`'s channel on the row's OWN input basis state is the explicit
       `Σ_{x < 2^m}` outer product.  A statement about `Circ.H` only; it does NOT mention
       `modMulMCP`, `cAddModN`, `N`, or `u < N`.

  (R2) `ShorBodyClears` — for EACH `x < 2^m` separately, the controlled-modmult loop's basis action
       leaves wire `q` of the work band at `0`.  This is where `u_j = a^(x mod 2^(j+1)) mod N < N`
       is proved — by induction on `j`, at a FIXED `x`.  `modMulMCP_correct` /
       `modmult_MCP_gate_apply_encode` are already per-`x` statements, so they apply verbatim.

⇒ the recorded obstruction ("nothing composes `modMulMCP_channel` over a superposition") is
DISCHARGED as a compositional obligation; what remains is (R1), which is `nparH` bookkeeping, and
(R2), which is the ordinary per-basis-state modexp induction. -/

/-- (R1) -/
def ShorPrefixSuper (dim m : Nat) (C1 : BaseCom dim) (ρ0 : DensityMat dim)
    (α : Nat → ℂ) (F : Nat → (Nat → Bool)) : Prop :=
  c_eval C1 ρ0
    = (∑ x ∈ Finset.range (2 ^ m), α x • f_to_vec dim (F x))
      * (∑ y ∈ Finset.range (2 ^ m), α y • f_to_vec dim (F y))ᴴ

/-- (R2) -/
def ShorBodyClears (m bits q : Nat) (g : (Nat → Bool) → (Nat → Bool))
    (F : Nat → (Nat → Bool)) : Prop :=
  ∀ x ∈ Finset.range (2 ^ m), g (F x) q = false

/-- ★★★★★★ **THE ROW'S BAND-2 GOAL, REDUCED TO (R1) + (R2) + the tail's `KZ`.**  This is the
    `ShorWorkClean`-shaped conclusion, at one wire, with no Σ anywhere in the hypotheses. -/
theorem shorWorkClean_at_wire_of_R1_R2
    (dim m bits q : Nat) (hq : q < dim)
    (C1 C2 C3 : BaseCom dim) (ρ0 : DensityMat dim)
    (α : Nat → ℂ) (F : Nat → (Nat → Bool)) (g : (Nat → Bool) → (Nat → Bool))
    (hR1 : ShorPrefixSuper dim m C1 ρ0 α F)
    (hrel : OuterRelabel dim C2 g)
    (hR2 : ShorBodyClears m bits q g F)
    (htail : ∀ ρ : DensityMat dim, ZeroAt dim q ρ → ZeroAt dim q (c_eval C3 ρ)) :
    ZeroAt dim q (c_eval (Com.useq C1 (Com.useq C2 C3)) ρ0) :=
  zeroAt_useq3_of_prefix_super_perm hq C1 C2 C3 ρ0 (Finset.range (2 ^ m)) α F g hR1 hrel hR2 htail


/-! # §9  ★★★★★★ **(R1) DISCHARGED** — the `nparH` PREFIX REALLY DOES PRODUCE THE Σ

`Ex1_ParallelH.lean` already proves `bandMat dim base n * zeroKet dim = uniformBand dim base n`
(`bandMat_on_zeros`), i.e. `H^{⊗n}|0…0⟩ = 2^{-n/2} Σ_x |x⟩`.  ⚠ **THAT IS NOT `shor`'s INPUT.**
`shor`'s `assumes` puts `|rev(bits,1)⟩` on `q[m, m+bits)`, so the state the `nparH` band sees is a
basis state that is `|0⟩` ON THE BAND and ARBITRARY above it.  §9a generalises the existing
induction off `zeroKet` by carrying a BACKGROUND assignment `bg`; the peel is identical
(`f_to_vec_H_proved` + the `snoc` bookkeeping), and the only new hypothesis is the one that was
implicit before: `bg` is `false` on the band.

⇒ combined with §4, the `shor` row's band-2 goal is reduced to (R2) ALONE. -/

/-- the band `[base, base+n)` carrying the index `x`, over an arbitrary BACKGROUND `bg` elsewhere.
    At `bg = fun _ => false` this is `Ex1.bandAssign` (`bandOver_false`). -/
def bandOver (bg : Nat → Bool) (base n x : Nat) : Nat → Bool :=
  fun j => if base ≤ j ∧ j < base + n then Nat.testBit x (j - base) else bg j

theorem bandOver_false (base n x : Nat) : bandOver (fun _ => false) base n x = bandAssign base n x :=
  rfl

theorem bandOver_zero (bg : Nat → Bool) (base x : Nat) : bandOver bg base 0 x = bg := by
  funext j; simp only [bandOver]; rw [if_neg]; omega

theorem bandOver_at_top (bg : Nat → Bool) (base n x : Nat) :
    bandOver bg base n x (base + n) = bg (base + n) := by
  simp only [bandOver]; rw [if_neg]; omega

/-- ★★★★★ **`bandOver` IS THE CONTIGUOUS INSTANCE OF `Ex1W.bandOverW`** — the same bridge
    `Ex1.bandAssign_eq_bandAssignW` draws for the zero-background pair, so the generic Hadamard
    theorem `Ex1.hBandCom_makes_uniform_over` reaches this lane's state shape.
    ⚠ `bandOver` is generic and arguably belongs beside `bandAssign` in `Ex1_ParallelH`; it is left
    here only because the lane has many users of it, and moving it is its own step. -/
theorem bandOver_eq_bandOverW (bg : Nat → Bool) (base : Nat) :
    ∀ n x, bandOver bg base n x = FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n x := by
  intro n
  induction n with
  | zero => intro x; exact bandOver_zero bg base x
  | succ k ih =>
      intro x
      rw [FormalRV.QParam.Ex1W.bandOverW_succ, ← ih]
      funext j
      by_cases hj : j = base + k
      · subst hj
        rw [update_eq]
        simp only [bandOver]
        rw [if_pos (by omega)]
        congr 1
        omega
      · rw [update_neq _ _ _ _ hj]
        simp only [bandOver]
        by_cases hin : base ≤ j ∧ j < base + k
        · rw [if_pos (by omega), if_pos hin]
        · rw [if_neg (by omega), if_neg hin]

/-- OFF the band, `bandOver` IS the background — this is what carries `shor`'s data band through. -/
theorem bandOver_off (bg : Nat → Bool) (base n x j : Nat) (h : ¬ (base ≤ j ∧ j < base + n)) :
    bandOver bg base n x j = bg j := by
  simp only [bandOver]; rw [if_neg h]

theorem bandOver_snoc_false (bg : Nat → Bool) (base n x : Nat) (hx : x < 2 ^ n) :
    update (bandOver bg base n x) (base + n) false = bandOver bg base (n + 1) x := by
  funext j
  by_cases hj : j = base + n
  · subst hj
    rw [update_eq]
    simp only [bandOver]
    rw [if_pos (by omega), show base + n - base = n by omega]
    exact (Nat.testBit_lt_two_pow hx).symm
  · rw [update_neq _ _ _ _ hj]
    simp only [bandOver]
    by_cases hb : base ≤ j ∧ j < base + n
    · rw [if_pos hb, if_pos (by omega)]
    · rw [if_neg hb, if_neg (by omega)]

theorem bandOver_snoc_true (bg : Nat → Bool) (base n x : Nat) (hx : x < 2 ^ n) :
    update (bandOver bg base n x) (base + n) true = bandOver bg base (n + 1) (2 ^ n + x) := by
  funext j
  by_cases hj : j = base + n
  · subst hj
    rw [update_eq]
    simp only [bandOver]
    rw [if_pos (by omega), show base + n - base = n by omega,
      Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
    rfl
  · rw [update_neq _ _ _ _ hj]
    simp only [bandOver]
    by_cases hb : base ≤ j ∧ j < base + n
    · rw [if_pos hb, if_pos (by omega),
        Nat.testBit_two_pow_add_gt (by omega : j - base < n)]
    · rw [if_neg hb, if_neg (by omega)]

/-- ★★★★★★ **`H^{⊗n}` ON A BASIS STATE THAT IS `|0⟩` ON THE BAND.**  The generalisation of
    `Ex1.bandMat_on_zeros` off `zeroKet`.  ABSTRACT `dim`, `base`, `n`, and ABSTRACT background. -/
theorem bandMat_on_bg (dim base : Nat) (bg : Nat → Bool) :
    ∀ n, base + n ≤ dim → (∀ j, base ≤ j → j < base + n → bg j = false) →
      bandMat dim base n * f_to_vec dim bg
        = ((Real.sqrt 2 / 2 : ℂ)) ^ n •
            ∑ x ∈ Finset.range (2 ^ n), f_to_vec dim (bandOver bg base n x) := by
  intro n
  induction n with
  | zero =>
      intro _ _
      rw [bandMat_zero, Matrix.one_mul, pow_zero, one_smul, pow_zero,
        Finset.sum_range_one, bandOver_zero]
  | succ n ih =>
      intro hn hbg
      have hlt : base + n < dim := by omega
      have ihn := ih (by omega) (fun j h1 h2 => hbg j h1 (by omega))
      have hz : bg (base + n) = false := hbg (base + n) (by omega) (by omega)
      rw [bandMat_succ, Matrix.mul_assoc, ihn, Matrix.mul_smul, Matrix.mul_sum]
      have hterm : ∀ x ∈ Finset.range (2 ^ n),
          pad_u dim (base + n) hMatrix * f_to_vec dim (bandOver bg base n x)
            = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (bandOver bg base (n + 1) x)
              + (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (bandOver bg base (n + 1) (2 ^ n + x)) := by
        intro x hx
        rw [Finset.mem_range] at hx
        rw [f_to_vec_H_proved dim (base + n) hlt, bandOver_at_top, hz,
          bandOver_snoc_false bg base n x hx, bandOver_snoc_true bg base n x hx]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
        ← smul_add, smul_smul, ← pow_succ]
      rw [show (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n by ring, Finset.sum_range_add]

/-- the SHAPE §4 consumes: a per-index amplitude family (here CONSTANT `(√2/2)^n`). -/
theorem hBandCom_super (dim base n : Nat) (bg : Nat → Bool)
    (hfit : base + n ≤ dim) (hbg : ∀ j, base ≤ j → j < base + n → bg j = false) :
    c_eval (hBandCom dim base n) (f_to_vec dim bg * (f_to_vec dim bg)ᴴ)
      = (∑ x ∈ Finset.range (2 ^ n),
            ((Real.sqrt 2 / 2 : ℂ)) ^ n • f_to_vec dim (bandOver bg base n x))
        * (∑ y ∈ Finset.range (2 ^ n),
            ((Real.sqrt 2 / 2 : ℂ)) ^ n • f_to_vec dim (bandOver bg base n y))ᴴ := by
  rw [c_eval_hBandCom dim base n, conj_pure, bandMat_on_bg dim base bg n hfit hbg,
      Finset.smul_sum]

/-! ## §9b  ★★★★★★ **THE `shor` BAND-2 GOAL, WITH (R1) DISCHARGED** -/

theorem zeroAt_after_hBand_of_perBasis (dim m q : Nat) (bg : Nat → Bool)
    (hfit : m ≤ dim) (hq : q < dim) (hbg : ∀ j, j < m → bg j = false)
    (C2 : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool)) (hrel : OuterRelabel dim C2 g)
    (hR2 : ∀ x ∈ Finset.range (2 ^ m), g (bandOver bg 0 m x) q = false) :
    ZeroAt dim q
      (c_eval (Com.useq (hBandCom dim 0 m) C2) (f_to_vec dim bg * (f_to_vec dim bg)ᴴ)) :=
  zeroAt_of_prefix_super_perm hq (hBandCom dim 0 m) C2 _ (Finset.range (2 ^ m))
    (fun _ => ((Real.sqrt 2 / 2 : ℂ)) ^ m) (bandOver bg 0 m) g
    (hBandCom_super dim 0 m bg (by omega) (fun j _ h2 => hbg j (by omega)))
    hrel hR2

/-- …and with the TAIL (`qftInv ⨾ measurePhase`) folded in, which only has to PRESERVE `ZeroAt` —
    i.e. exactly what the row's `KZ` calculus already gives at a work-band wire. -/
theorem zeroAt_after_hBand_three_stage (dim m q : Nat) (bg : Nat → Bool)
    (hfit : m ≤ dim) (hq : q < dim) (hbg : ∀ j, j < m → bg j = false)
    (C2 C3 : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool)) (hrel : OuterRelabel dim C2 g)
    (hR2 : ∀ x ∈ Finset.range (2 ^ m), g (bandOver bg 0 m x) q = false)
    (htail : ∀ ρ : DensityMat dim, ZeroAt dim q ρ → ZeroAt dim q (c_eval C3 ρ)) :
    ZeroAt dim q
      (c_eval (Com.useq (hBandCom dim 0 m) (Com.useq C2 C3))
        (f_to_vec dim bg * (f_to_vec dim bg)ᴴ)) :=
  zeroAt_useq3_of_prefix_super_perm hq (hBandCom dim 0 m) C2 C3 _ (Finset.range (2 ^ m))
    (fun _ => ((Real.sqrt 2 / 2 : ℂ)) ^ m) (bandOver bg 0 m) g
    (hBandCom_super dim 0 m bg (by omega) (fun j _ h2 => hbg j (by omega)))
    hrel hR2 htail

/-- ⚠ the `shor` INPUT satisfies the background hypothesis: `Ex1.bandAssign m bits R` is `false`
    on `[0, m)`.  (This is the row's own `assumes`, read as a basis function.) -/
theorem shor_input_clean_below_m (m bits R : Nat) : ∀ j, j < m → bandAssign m bits R j = false := by
  intro j hj
  simp only [bandAssign]
  rw [if_neg (by omega)]

/-- ★★★★★★ **THE `shor` BAND-2 GOAL, AT THE ROW'S OWN INPUT STATE.**  `pureOf dim (bandAssign …)`
    is the `ShorWorkClean` input verbatim (both `pureOf`s in the tree are
    `f_to_vec dim f * (f_to_vec dim f)ᴴ`).  ⇒ (R1) is GONE; only (R2) and the tail's `KZ` remain. -/
theorem shorWorkClean_wire_of_R2 (dim m bits R q : Nat)
    (hfit : m ≤ dim) (hq : q < dim)
    (C2 C3 : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool)) (hrel : OuterRelabel dim C2 g)
    (hR2 : ∀ x ∈ Finset.range (2 ^ m), g (bandOver (bandAssign m bits R) 0 m x) q = false)
    (htail : ∀ ρ : DensityMat dim, ZeroAt dim q ρ → ZeroAt dim q (c_eval C3 ρ)) :
    ZeroAt dim q
      (c_eval (Com.useq (hBandCom dim 0 m) (Com.useq C2 C3))
        (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (bandAssign m bits R))) :=
  zeroAt_after_hBand_three_stage dim m q (bandAssign m bits R) hfit hq
    (shor_input_clean_below_m m bits R) C2 C3 g hrel hR2 htail

/-- ⚠⚠ **AND THE POST-`nparH` BASIS STATES ARE THE RIGHT ONES** — `bandOver (bandAssign m bits R)
    0 m x` holds `x` on `[0, m)`, STILL holds `rev(bits,1)` on `[m, m+bits)`, and is `false`
    on the work band `[m+bits, …)`.  That is the state (R2)'s modexp induction starts from. -/
theorem bandOver_shor_input_data (m bits R x j : Nat) (h1 : m ≤ j) :
    bandOver (bandAssign m bits R) 0 m x j = bandAssign m bits R j :=
  bandOver_off _ 0 m x j (by omega)

theorem bandOver_shor_input_band (m bits R x j : Nat) (h : j < m) :
    bandOver (bandAssign m bits R) 0 m x j = Nat.testBit x j := by
  simp only [bandOver]; rw [if_pos (by omega), Nat.sub_zero]

theorem bandOver_shor_input_work (m bits R x j : Nat) (h : m + bits ≤ j) :
    bandOver (bandAssign m bits R) 0 m x j = false := by
  rw [bandOver_shor_input_data m bits R x j (by omega)]
  simp only [bandAssign]; rw [if_neg (by omega)]


/-! # §10  THE LAST LINK — `nparH(m, 0)` AS A **CALL** LOWERS TO `hBandCom dim 0 m`

`Ex1.hLayer_lowers` is stated for the gadget BODY read through an environment (`(GExpr.var bv).eval
env aenv = base`).  A CALL does not arrive that way: `Elab.elab_call_idM` substitutes the arguments
as `GExpr.lit`s, so the body reaching `elabAt` is
`forRange "i" 0 (lit n) (H (lit base + var "i"))` — LITERALS, not variables, and `hLayer_lowers`
does not apply to it.  §10 is that one missing step, by the same two rewrites `elab_hLayer` uses.

⚠ generic in `genv`: nothing here mentions `shGadgets`, so it is not a `shor` lemma. -/

theorem elab_hLayer_lit (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (base n : Nat) :
    FormalRV.QParam.elabAt genv aenv (f + 2) env
        (Circ.forRange "i" (.lit 0) (.lit n) (Circ.H (.add (.lit base) (.var "i"))))
      = FormalRV.QParam.unrollAsc (fun k => Circ.H (.lit (base + k))) n := by
  rw [FormalRV.QParam.elab_forRange]
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.sub_zero]
  congr 1
  funext k
  rw [FormalRV.QParam.elab_H]
  congr 2
  show (GExpr.add (.lit base) (.var "i")).eval (("i", 0 + k) :: env) aenv = _
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]

/-- ★★★★★ **THE CALL-SHAPED BODY LOWERS TO THE HADAMARD BAND.** -/
theorem hLayer_lit_lowers (genv : GadgetEnv) (aenv : ArrEnv) (dim f : Nat) (env venv : VarEnv)
    (base n : Nat) :
    Circ.toBaseCom aenv dim
        (FormalRV.QParam.elabAt genv aenv (f + 2) env
          (Circ.forRange "i" (.lit 0) (.lit n) (Circ.H (.add (.lit base) (.var "i"))))) venv 0
      = some (hBandCom dim base n) := by
  rw [elab_hLayer_lit genv aenv f env base n,
      FormalRV.QParam.Ex1.toBaseCom_unrollAsc_H aenv dim base venv 0 n, Nat.zero_add]

end FormalRV.QParamSpec.CorpusShorRow.WorkBand

#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_zero
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_smul
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_finset_sum
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_outer
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_c_eval_of_support_mix
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_c_eval_of_pair_support
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.outerRelabel_cskip
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.outerRelabel_useq
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.outerRelabel_embedU_gate
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.gateCom_X_eq
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.gateCom_CX_eq
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.gateCom_CCX_eq
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.outerRelabel_gateCom
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_of_prefix_super
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_of_prefix_super_perm
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_of_prefix_super_gate
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_useq3_of_prefix_super_perm
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.avF_distinct
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.avF_wire1
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.av_gate_clears
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_of_perm_on_support
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.antivacuity
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.outer_ne_zero
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.not_zeroAt_outer_of_true
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.ctlF_wire1
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.hg_is_load_bearing
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.shorWorkClean_at_wire_of_R1_R2
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.bandOver_false
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.bandOver_zero
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.bandOver_at_top
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.bandOver_off
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.bandOver_snoc_false
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.bandOver_snoc_true
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.bandMat_on_bg
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.hBandCom_super
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_after_hBand_of_perBasis
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.zeroAt_after_hBand_three_stage
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.shor_input_clean_below_m
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.shorWorkClean_wire_of_R2
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.bandOver_shor_input_data
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.bandOver_shor_input_band
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.bandOver_shor_input_work
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.outerRelabel_carries_a_superposition
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.elab_hLayer_lit
#print axioms FormalRV.QParamSpec.CorpusShorRow.WorkBand.hLayer_lit_lowers


/-! # §B ★ THE `nparH` CALL, PINNED — not the body; `elab_call_idM` makes those different terms -/

namespace FormalRV.QParamSpec.CorpusShorRow.NparHPin

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam
open FormalRV.QParam.Ex1
open FormalRV.QParamSpec.CorpusShor

/-- the corpus's `nparH` gadget, at the parse. -/
theorem nparH_defines :
    ∃ d : GadgetDef, GadgetEnv.find shGadgets "nparH" = some d
      ∧ d.params = ["n", "base"]
      ∧ d.body = Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.H ((GExpr.var "base").add (.var "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

-- ⚠ `idm_isId` MOVED to `Audit/Vanilla/Proof.lean` (the common ancestor of this
--   file and `ProgramRow.lean`, which each had a byte-identical `rfl` copy).

/-- ⚠ `Ex1.hLayer_lowers` does NOT apply to a CALL: `elab_call_idM` substitutes the arguments as
    `GExpr.lit`s, so the body reaching `elabAt` has LITERALS where `hLayer` has variables.  This is
    the same two-rewrite proof at the literal shape. -/
theorem elab_hLayer_lit (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (base n : Nat) :
    elabAt genv aenv (f + 2) env
        (Circ.forRange "i" (.lit 0) (.lit n) (Circ.H (.add (.lit base) (.var "i"))))
      = unrollAsc (fun k => Circ.H (.lit (base + k))) n := by
  rw [elab_forRange]
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.sub_zero]
  congr 1
  funext k
  rw [elab_H]
  congr 2
  show (GExpr.add (.lit base) (.var "i")).eval (("i", 0 + k) :: env) aenv = _
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]

/-- ★★★★★★ **THE CORPUS'S `nparH` CALL LOWERS TO `hBandCom`.**  ∀ `dim`, ∀ fuel `≥ 3`,
    ∀ argument expressions, ∀ environments.  ⇒ `shorwork_linearity.lean` §9's `hBandCom dim 0 m`
    is the `shor` program's first statement, not a stand-in for it. -/
theorem nparH_call_lowers (dim fu : Nat) (env venv : VarEnv) (nE bE : GExpr) :
    Circ.toBaseCom [] dim
        (elabAt shGadgets [] (fu + 3) env
          (Circ.call "nparH" [nE, bE] (MapExpr.gen (GExpr.var "#i")))) venv 0
      = some (hBandCom dim (bE.eval env []) (nE.eval env [])) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := nparH_defines
  show Circ.toBaseCom [] dim (elabAt shGadgets [] (fu + 2 + 1) env _) venv 0 = _
  rw [elab_call_idM shGadgets [] (fu + 2) env hfind [nE, bE] idm_isId, hparams, hbody]
  show Circ.toBaseCom [] dim
      (elabAt shGadgets [] (fu + 1 + 1) env
        (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
          (Circ.H ((GExpr.lit (bE.eval env [])).add (.var "i"))))) venv 0 = _
  rw [elab_hLayer_lit shGadgets [] fu env (bE.eval env []) (nE.eval env []),
      toBaseCom_unrollAsc_H [] dim (bE.eval env []) venv 0 (nE.eval env []), Nat.zero_add]

/-- the `shor` program's OWN call site: `nparH(m, 0)` under `shorEnv`-style bindings. -/
theorem nparH_call_lowers_at_shor (dim fu m : Nat) (env venv : VarEnv)
    (hm : (GExpr.var "m").eval env [] = m) :
    Circ.toBaseCom [] dim
        (elabAt shGadgets [] (fu + 3) env
          (Circ.call "nparH" [GExpr.var "m", GExpr.lit 0] (MapExpr.gen (GExpr.var "#i")))) venv 0
      = some (hBandCom dim 0 m) := by
  rw [nparH_call_lowers dim fu env venv (GExpr.var "m") (GExpr.lit 0), hm]
  rfl

end FormalRV.QParamSpec.CorpusShorRow.NparHPin

#print axioms FormalRV.QParamSpec.CorpusShorRow.NparHPin.nparH_defines
#print axioms FormalRV.QParamSpec.CorpusShorRow.NparHPin.elab_hLayer_lit
#print axioms FormalRV.QParamSpec.CorpusShorRow.NparHPin.nparH_call_lowers
#print axioms FormalRV.QParamSpec.CorpusShorRow.NparHPin.nparH_call_lowers_at_shor
