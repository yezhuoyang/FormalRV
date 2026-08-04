/-
  FormalRV.Descent.RossSelinger
  ═════════════════════════════
  **THE ε-APPROXIMATE T-COUNT: Ross–Selinger as a NAMED CONTRACT, and the COMPOSITION
  theorem that turns per-rotation contracts into a whole-program error/T-count budget.**

  ## Why an ε-approximate count is the only honest kind

  `Descent/ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT m (hm : 4 ≤ m)` PROVES that the
  exact inverse QFT is not the unitary of ANY exactly-Clifford+T circuit (`ζ₁₆` has degree
  `φ(16) = 8` over `ℚ`, while the Clifford+T matrix entries live in a degree-4 field —
  `finrank_cyclo8 = 4`).  So an EXACT T-count for the exact inverse QFT DOES NOT EXIST.  What can
  exist is a T-count for an ε-APPROXIMATION, and that is what this module prices.

  Ross–Selinger is a constructive, published, CLASSICAL algorithm: for a z-rotation angle and any
  `ε > 0` it emits a Clifford+T circuit within `ε` in operator norm at T-count `K + 3·log₂(1/ε)`.
  This repo deliberately refuses Solovay–Kitaev as an axiom (`Core/CliffordTRotations`,
  `Core/ApproxQFT`), and it refuses RS as an axiom for the same reason.  **`RSInstance` below is a
  `structure`, never an `axiom`.**  Proving RS is a separate months-scale number-theory development
  (the grid problem in `ℤ[ω]`); it is NOT done here and NO theorem in this file claims it.

  ## What is delivered

  * **§1 `RSInstance w` — the contract, repairing `DepthPrice.SynthesisPrice`.**  Four concrete
    repairs over that structure (`Descent/DepthPrice.lean:353`), whose own header flags the first
    two as open:
      1. **The PPM fragment is TIED TO THE SYNTHESIZED OPERATOR, denotationally.**
         `SynthesisPrice` takes an abstract `C : CliffordTToPPMProgContract` whose fields are only
         `wf` and `countMagicCCZ = 0`; `DepthPrice.oneTCompiler_is_semantically_blind` PROVES such
         a `C` may map every circuit at every width to the same one-`useT` program.  Here there is
         no abstract compiler: the realizer is a `List RotN` and the fragment is
         `ExactShorPPM.lowerFlatN w 0 rots`, the repo's OWN verified lowering, whose per-branch
         semantics is the THEOREM `ExactShorPPM.lowerFlatN_denote` — reproduced as
         `RSInstance.ppm_realizes_rots`.  Blindness is structurally impossible.
      2. **`tcount` is NOT A DECLARED FIELD.**  It is `tOf P.rots`, the number of depth-`≥ 3`
         rotations the realizer actually contains, which `ExactShorPPM.lowerFlatN_magicT` shows IS
         `Resource.countMagicT` of the emitted fragment (`RSInstance.tcount_eq_ppm_magicT`).  There
         is no slack in which to declare a T-count the fragment does not pay.
      3. **`tcount` is tied to `eps` FROM BOTH SIDES.**  `SynthesisPrice` has only the
         information-theoretic FLOOR.  `RSInstance` keeps the floor (`tcount_floor`, whence
         `no_free_lunch`) and ADDS the Ross–Selinger CEILING
         `tcount ≤ rsK + 3·log₂(1/eps)` (`tcount_ceiling`) — the actual RS guarantee, and the only
         field that makes §5's asymptotic form sayable.  Both bound the SAME `tOf rots`
         (`tcount_sandwich`), and both are monotone in `log₂(1/ε)` via `DepthPrice.rsFloor`, which
         is reused rather than renamed.
      4. **Ancillas are allowed twice over.**  `w` is a parameter with only `target.width ≤ w`
         required, so the realizer may act on spare wires of the register (`rsInstance_ancilla`);
         and `lowerFlatN` allocates its own magic ancillas ABOVE `w`, counted by
         `ExactShorPPM.ancAmpsN`.
  * **§2 what one instance yields**: `no_free_lunch`, `tcount_gt_of_eps_lt`, `tcount_sandwich`,
    `absurd_instance_excluded`, and — the anti-decoration theorem — `rots_ne_nil_of_eps_lt_one`:
    an instance advertising ANY informative accuracy (`eps < 1`) must emit a non-empty Clifford+T
    sequence whose PPM fragment consumes at least one genuine `|T⟩`.
  * **§3 THE COMPOSITION — the reusable deliverable.**  `rs_composition_error_le`: the whole
    synthesized program `rsRots L` is within `∑ᵢ εᵢ` (NOT `length · max ε`) of the exact rotation
    product of the targets.  `rsRots_magicT_eq_total`: its true T-count is `∑ᵢ tcountᵢ`, paid out
    of the shared counter `Resource.countMagicT` on the ACTUAL emitted `PPMProg`.
    `rsRots_deepMagicCount_zero`: and that count is not an under-count, because the synthesized
    program has `magicDepth ≤ 3`, so `ExactShorPPM.deepMagicCount` of it is ZERO.  The telescoping
    is `Descent/ApproxError.prod_dist_le`, the norm side conditions are
    `Descent/UnitaryNorm.norm_one_le_one` and `DepthPrice.norm_denote_le_one`; nothing is reproved.
    The two small citable lemmas are `zip_map_norm_sub_le_sum` and its free/priced refinement
    `zip_map_norm_sub_le_sum_filter` (which strictly generalises
    `DepthPrice.zip_map_norm_sum_le_countP`: constant `e` recovers `countP · ε`).
  * **§4 the DEEP-ROTATION COUNT of the REAL program, parametric.**  Every rung of
    `ExactQFTInPPM.cpRungRots d` is three `Z`-rotations at exponent `d + 2`, so a distance-`d` rung
    is deep iff `d ≥ 2`; summing over the countdown gives, for EVERY `m`,
    `2 · deepCount (exactIQFTRots m) = 3·(m−1)·(m−2)`, i.e. three per unordered pair of wires at
    distance `≥ 2`.  The bit-reversal cascade (`ExactQFTFull.bitRevCascadeRots`), the H layer and
    the ORACLE are all `ofRot` images and contribute ZERO, so the deep rotations of
    `ExactShorPPM.exactQpeRotsN (k+1) (gateRots g)` — the rotation list `exactShorPPM` actually
    lowers — number exactly `3·k·(k−1)/2`, independent of the oracle.
  * **§5 the asymptotic shape, honestly.**  With all `εᵢ = ε/D` at `D = L.length > 0`, total error
    `≤ ε` and total T-count `≤ D·(K + 3·log₂(D/ε))`.  Stated over `Real.logb 2` (there is no clean
    `ℕ`-valued `log₂` for this: the RS ceiling is a real-number bound and `Nat.log2` would silently
    floor it in the WRONG direction for an upper bound).
  * **§6 non-degenerate inhabitation**, at a genuinely deep target with a REAL realizer: target
    `π/16` (depth 4, `DepthPrice.demoDeepTarget`, provably not an `RAngle` value), realizer the
    single `π/8` rotation, accuracy `1/2` by a proved operator-norm bound (`pi8_approximates_pi16`,
    from the merge law `rotOf_mul_same` plus `DepthPrice.identity_approximates_pi16`), `tcount = 1`
    which is EXACTLY `countMagicT` of the emitted fragment.  Not a blind compiler, not the identity
    realizer, `eps = 1/2 < 1` so the floor bites.

  ## ⚠⚠ HONEST SCOPE — read before citing anything here

  * **ROSS–SELINGER IS NOT PROVED.**  `tcount_ceiling` is a CONTRACT FIELD.  Nothing in this repo
    constructs an RS synthesizer, and nothing here proves that `K + 3·log₂(1/ε)` T gates SUFFICE
    for any angle.  Every theorem below that mentions a T-count is CONDITIONAL on supplied
    instances; that is why no name in this file is of the form `..._tcount_is_...` or
    `..._exact_tcount`.  §6's witness is a SATISFIABILITY witness at `ε = 1/2` — a crude accuracy
    the merge law happens to certify — not an RS synthesizer.
  * **`tcount_floor` is a DECLARATION DISCIPLINE, not a proved synthesis lower bound**, exactly as
    in `DepthPrice`'s header.  It says `2^(−tcount) ≤ eps`, the information-theoretic direction.
    This repo proves no Ω(log(1/ε)) counting theorem.  Consequence: an exactly-representable
    target must enter with `eps = 2^(−tcount)` and true error `0`; a conservatism, not unsoundness.
  * **The T-count is the T-count OF THE SYNTHESIZED PROGRAM, at the `lowerFlatN` interface.**  It
    counts `useT` markers of `lowerFlatN w 0 rots`.  That number is a TRUE T-count here — and only
    here — because `rots_cliffordT` forces `magicDepth rots ≤ 3`, where every consumed magic state
    is a `|T⟩` (`rsRots_deepMagicCount_zero`).  ⚠ `Resource.countMagicT` on the UNSYNTHESIZED
    program (`ExactShorPPM.exactShorPPM`) is an UNDER-COUNT — its own docstring says so
    (`exactShorPPM_magicT`), and `exactShorPPM_magic_is_not_all_T` proves the deficit is strictly
    positive.  Do not quote that number as a T-count; quote the synthesized one.
  * **The ideal object is the rotation-layer product `RotN.denoteSeq`, not `uc_eval (QFTinv m)`.**
    Both sides of every §3 bound are `Descent/RotN` denotations.  `ExactQFTFull.
    uc_eval_QFTinv_eq_exactIQFTFull` is the bridge to the circuit and is deliberately NOT composed
    here: doing so drags in the scalar `exactIQFTFullPhase` and the MSB/LSB frame, which is another
    module's business.
  * **§3 bounds the OPERATOR distance, and §3.1 transports it to a STATE distance** via
    `Descent/OpNormBridge.l2dist_mul_le_opNorm_of_le`.  Neither is a success-probability bound:
    feeding an `l2dist` into `probability_of_success` is `Shor/ApproxTransfer`'s job and is not
    done here.  In particular NOTHING in this file re-derives or perturbs
    `FixedBridgeProof.frameSuccessProb_ge_kappa`, which is about the EXACT compiled program.
  * **§4 counts DEEP ROTATIONS, not T gates.**  `DepthPrice.deepCount` is reused verbatim; it is a
    rung count.  A free (depth-`≤ 3`) rung still consumes one `|T⟩` when its depth is exactly 3
    (`DepthPrice.depth_three_is_a_T`), which is why §3.3's whole-program ledger SPLITS the bill
    into `freeTCount` (already Clifford+T, no synthesis) and `synthTCount` (bought from instances).
  * **This module is not in `FormalRV.lean`.**  Its author was scoped to one file and must not edit
    the build root.  It imports `Descent/ExactQFTFull` (which transitively supplies `DepthPrice`,
    `ExactShorPPM`, `ExactQFTInPPM`, `ExactSynthesisImpossible`, `UnitaryNorm`, `ApproxError` and
    the shared `Resource` counters) and `Descent/OpNormBridge`.
  * **Sibling modules, not duplicated:** `Descent/DepthPrice.lean` prices `RotN` targets against an
    abstract PPM compiler (see repair 1); `Descent/SynthesisObligation.lean` prices
    `controlled_Rz`-parameterised `BaseUCom` ladder rungs against `AQFTCompile.compileLadder`.
    Neither has the RS ceiling, the sum-of-`εᵢ` composition, or the deep-rotation count of the real
    program, which are this module's content.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`.  `#verify_clean` on every theorem.
-/
import FormalRV.Descent.ExactQFTFull
import FormalRV.Descent.OpNormBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.RossSelinger

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Framework
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.RotN
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent.ExactQFTFull
open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

/-! ## §0. REUSABLE NORM AND SEQUENCING LEMMAS.

Three facts the composition needs that no existing module states.  Everything else — the
telescoping (`Approx.prod_dist_le`), `‖1‖ ≤ 1` (`UnitaryNorm.norm_one_le_one`), per-rotation
contractivity (`DepthPrice.norm_denote_le_one`) and `denoteSeq = List.prod ∘ reverse`
(`DepthPrice.denoteSeq_eq_prod_reverse`) — is consumed verbatim. -/

/-- A one-element rotation sequence denotes its single rotation.  (`denoteSeq` multiplies later
rotations on the LEFT, `Descent/RotN.lean:138`.) -/
theorem denoteSeq_singleton (n : Nat) (r : RotN) : denoteSeq n [r] = denote n r := by
  rw [denoteSeq_cons, denoteSeq_nil, one_mul]

/-- **★ A ROTATION SEQUENCE IS A CONTRACTION.**  The `hU` side condition of
`Approx.prod_dist_le` for the SYNTHESIZED side, where each factor is itself a whole rotation
sequence rather than a single rotation.  (`DepthPrice.norm_denote_le_one` is the single-rotation
case; this is its product closure, via `Approx.prod_norm_le_one`.) -/
theorem norm_denoteSeq_le_one (n : Nat) (rs : List RotN) : ‖denoteSeq n rs‖ ≤ 1 := by
  rw [FormalRV.Descent.DepthPrice.denoteSeq_eq_prod_reverse]
  refine FormalRV.Descent.Approx.prod_norm_le_one
    FormalRV.Descent.UnitaryNorm.norm_one_le_one _ ?_
  intro U hU
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hU
  exact FormalRV.Descent.DepthPrice.norm_denote_le_one n r

/-- **★ SUBSTITUTING A SEQUENCE FOR EACH ROTATION IS STILL A `List.prod`** — the shape
`Approx.prod_dist_le` consumes, for the gate-replacement compiler `f`.  Generic in the index type
so it serves both §3's `List (RSInstance w)` and §3.3's `List RotN`. -/
theorem denoteSeq_flatten_map {α : Type*} (n : Nat) (f : α → List RotN) :
    ∀ L : List α,
      denoteSeq n ((L.map f).flatten) = (L.reverse.map (fun a => denoteSeq n (f a))).prod
  | [] => by simp
  | a :: t => by
      show denoteSeq n (f a ++ (t.map f).flatten) = _
      rw [denoteSeq_append, denoteSeq_flatten_map n f t, List.reverse_cons, List.map_append,
        List.prod_append]
      simp

/-- The per-position sum bound with a PER-POSITION budget `e a` — the refinement of
`DepthPrice.zip_map_norm_sum_le_countP` that turns `length · ε` into `∑ᵢ εᵢ`.  No sign hypothesis
on `e`: each position's own bound forces `0 ≤ e a`. -/
theorem zip_map_norm_sub_le_sum {α : Type*} {n : ℕ}
    (f g : α → Matrix (Fin n) (Fin n) ℂ) (e : α → ℝ) :
    ∀ L : List α, (∀ a ∈ L, ‖f a - g a‖ ≤ e a) →
      (((L.map f).zip (L.map g)).map (fun q => ‖q.1 - q.2‖)).sum ≤ (L.map e).sum := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a t ih =>
      intro h
      have hhead := h a List.mem_cons_self
      have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons]
      linarith

/-- **★★ THE FREE / PRICED REFINEMENT.**  Positions the classifier `p` rejects must agree EXACTLY
and contribute nothing; positions it accepts contribute at most their own `e a`.  So the total is
the sum over the FILTERED list.

Generalises `DepthPrice.zip_map_norm_sum_le_countP`, whose bound is the constant-`e` case: with
`e = fun _ => ε` the filtered sum IS `countP p · ε`, and that identity is PROVED below as
`sum_map_filter_const` rather than asserted.  Stated for an arbitrary index type and classifier so
it serves any gate-replacement compiler, not only this one. -/
theorem zip_map_norm_sub_le_sum_filter {α : Type*} {n : ℕ} (p : α → Bool)
    (f g : α → Matrix (Fin n) (Fin n) ℂ) (e : α → ℝ) :
    ∀ L : List α,
      (∀ a ∈ L, p a = false → f a = g a) →
      (∀ a ∈ L, p a = true → ‖f a - g a‖ ≤ e a) →
      (((L.map f).zip (L.map g)).map (fun q => ‖q.1 - q.2‖)).sum
        ≤ ((L.filter p).map e).sum := by
  intro L
  induction L with
  | nil => intro _ _; simp
  | cons a t ih =>
      intro hfree hdeep
      have htail := ih (fun x hx => hfree x (List.mem_cons_of_mem _ hx))
        (fun x hx => hdeep x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, List.filter_cons]
      cases hp : p a with
      | false =>
          rw [hfree a List.mem_cons_self hp, sub_self, norm_zero]
          simpa using htail
      | true =>
          have hh := hdeep a List.mem_cons_self hp
          simp only [if_true, List.map_cons, List.sum_cons]
          linarith

/-! ### §0.1 Counting and summing helpers (pure list arithmetic). -/

/-- `countP` over a flattened `map` is the sum of the per-block counts. -/
theorem countP_flatten_map {α : Type*} (q : RotN → Bool) (f : α → List RotN) :
    ∀ L : List α, ((L.map f).flatten).countP q = (L.map (fun a => (f a).countP q)).sum := by
  intro L
  induction L with
  | nil => rfl
  | cons a t ih =>
      show ((f a) ++ ((t.map f).flatten)).countP q = _
      rw [List.countP_append, ih]
      simp

/-- A `ℕ`-valued list sum casts termwise into `ℝ`. -/
theorem cast_sum_map {α : Type*} (f : α → Nat) :
    ∀ L : List α, (((L.map f).sum : Nat) : ℝ) = (L.map (fun a => (f a : ℝ))).sum := by
  intro L
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

/-- A sum of terms each `≤ b` is at most `length · b`.  (No sign hypothesis on `b`.) -/
theorem sum_le_length_mul {α : Type*} (g : α → ℝ) (b : ℝ) :
    ∀ L : List α, (∀ a ∈ L, g a ≤ b) → (L.map g).sum ≤ (L.length : ℝ) * b := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a t ih =>
      intro h
      have hhead := h a List.mem_cons_self
      have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have : ((t.length : ℝ) + 1) * b = (t.length : ℝ) * b + b := by ring
      rw [this]
      linarith

/-- Reversing the index list does not change a mapped sum — `denoteSeq`'s `List.prod` form runs
over the REVERSED list, while every budget is stated over the list itself. -/
theorem sum_map_reverse {α : Type*} (g : α → ℝ) :
    ∀ L : List α, ((L.reverse).map g).sum = (L.map g).sum := by
  intro L
  induction L with
  | nil => rfl
  | cons a t ih =>
      rw [List.reverse_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons]
      simp only [List.map_nil, List.sum_nil, add_zero]
      ring

/-- The same for a FILTERED mapped sum — the shape the free/priced bound produces. -/
theorem sum_map_filter_reverse {α : Type*} (p : α → Bool) (g : α → ℝ) :
    ∀ L : List α, (((L.reverse).filter p).map g).sum = ((L.filter p).map g).sum := by
  intro L
  induction L with
  | nil => rfl
  | cons a t ih =>
      rw [List.reverse_cons, List.filter_append, List.map_append, List.sum_append, ih,
        List.filter_cons]
      cases hp : p a <;> simp [hp, add_comm]

/-- **The constant-budget case of the filtered bound IS `countP · ε`.**  This is what makes
`zip_map_norm_sub_le_sum_filter` a generalisation of `DepthPrice.zip_map_norm_sum_le_countP`
rather than a rival: instantiate `e` at a constant and the two bounds coincide. -/
theorem sum_map_filter_const {α : Type*} (p : α → Bool) (c : ℝ) :
    ∀ L : List α, ((L.filter p).map (fun _ => c)).sum = (L.countP p : ℝ) * c := by
  intro L
  rw [List.map_const', List.sum_replicate, List.countP_eq_length_filter, nsmul_eq_mul]

/-- A sum of a constant term is `length · c`. -/
theorem sum_map_const {α : Type*} (g : α → ℝ) (c : ℝ) :
    ∀ L : List α, (∀ a ∈ L, g a = c) → (L.map g).sum = (L.length : ℝ) * c := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a t ih =>
      intro h
      have hhead := h a List.mem_cons_self
      have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [hhead, htail]
      ring

/-! ## §1. ★★★ THE ROSS–SELINGER CONTRACT.

One `RSInstance w` = *one deep rotation, synthesized once, at one accuracy*.  It is a `structure`;
it is never an `axiom`; every theorem downstream takes it as a hypothesis. -/

/-- **THE T-COUNT FUNCTION, DEFINED ON THE OBJECT.**  The number of depth-`≥ 3` rotations of a
sequence — which `ExactShorPPM.lowerFlatN_magicT` shows is exactly `Resource.countMagicT` of the
lowered `PPMProg`, at every ancilla/slot base.  Defined BEFORE the structure precisely so that
`tcount` cannot be a declared field with slack in it. -/
def tOf (rs : List RotN) : Nat := rs.countP (fun r => decide (3 ≤ r.angle.exp))

/-- **★★★ THE NAMED ROSS–SELINGER CONTRACT.**

`RSInstance w` says: *at width `w`, this depth-`≤ 3` (Clifford+T) rotation sequence realizes this
depth-`≥ 4` rotation to within `eps` in the operator norm, and its `tOf` T-count — which is
literally the `useT` count of the emitted `PPMProg` — sits between the information-theoretic floor
`log₂(1/eps)` and the Ross–Selinger ceiling `rsK + 3·log₂(1/eps)`.*

Field by field:

* `target`, `target_fits`, `target_deep` — the rotation being bought.  `target_fits` stops a Pauli
  factor addressed above `w` from being silently dropped by `axisMat` (`kindFn` returns `I` off
  support), which would let an accuracy be advertised for a target the norm never sees.
  `target_deep` records that RS is for exactly the rotations the four-angle IR cannot name
  (`DepthPrice.priced_iff_depth_ge_four`); the free ones need no synthesis.
* `rots`, `rots_cliffordT`, `rots_axisOK` — the REALIZER, as a rotation sequence.
  `rots_cliffordT : magicDepth rots ≤ 3` is the Clifford+T alphabet restriction, stated on the
  actual object (`AngleDepth.toRots?_isSome_iff` makes it equivalent to being convertible into the
  four-angle `Rot` IR).  `rots_axisOK` is `ExactShorPPM.AxisOK`, the side condition under which the
  repo's lowering is well-formed AND exact.  **ANCILLA-ASSISTED SYNTHESIS IS ALLOWED:** only
  `target.width ≤ w` is required, so `rots` may address any of the `w` wires
  (`rsInstance_ancilla`), and the lowering allocates further magic ancillas above `w`.
* `eps`, `eps_pos`, `accurate` — the declared accuracy, against the LITERAL rotation-layer
  denotation `RotN.denote w target`, so no angle convention can be misread.
* `tcount_floor` — **NO FREE LUNCH.** `2^(−tOf rots) ≤ eps`.  See the header: a declaration
  discipline in the RS direction, not a proved lower bound.
* `rsK`, `tcount_ceiling` — **THE ROSS–SELINGER GUARANTEE ITSELF**, the one field that is a genuine
  named contract rather than a discipline: the T-count is at most `rsK + 3·log₂(1/eps)`, with
  `DepthPrice.rsFloor eps = log₂(1/eps)` reused rather than renamed.  This repo does NOT prove that
  such a synthesizer exists. -/
structure RSInstance (w : Nat) where
  /-- The deep rotation being synthesized. -/
  target : RotN
  /-- Its Pauli support fits in `w`; the remaining wires are available as ancillas. -/
  target_fits : target.width ≤ w
  /-- RS is for the rotations the four-angle IR cannot name. -/
  target_deep : 4 ≤ target.angle.exp
  /-- The Clifford+T realizer, as a rotation sequence. -/
  rots : List RotN
  /-- The realizer is Clifford+T: no rotation deeper than `π/8`. -/
  rots_cliffordT : magicDepth rots ≤ 3
  /-- The realizer lowers to a well-formed `PPMProg` at width `w`, exactly. -/
  rots_axisOK : ∀ r ∈ rots, FormalRV.Descent.ExactShorPPM.AxisOK w r
  /-- The declared accuracy. -/
  eps : ℝ
  eps_pos : 0 < eps
  /-- The accuracy, against the LITERAL rotation-layer denotation of `target` at width `w`. -/
  accurate : ‖denoteSeq w rots - denote w target‖ ≤ eps
  /-- **NO FREE LUNCH.** `2^(−tcount) ≤ eps`, on the T-count the fragment actually pays. -/
  tcount_floor : 1 / (2 : ℝ) ^ (tOf rots) ≤ eps
  /-- The Ross–Selinger constant. -/
  rsK : Nat
  /-- **★ THE ROSS–SELINGER GUARANTEE (a NAMED CONTRACT, not proved here).** -/
  tcount_ceiling : (tOf rots : ℝ) ≤ (rsK : ℝ) + 3 * FormalRV.Descent.DepthPrice.rsFloor eps

namespace RSInstance

variable {w : Nat}

/-- The T-count of an instance: not a field, but the depth-`≥ 3` count of the actual realizer. -/
abbrev tcount (P : RSInstance w) : Nat := tOf P.rots

/-- **THE EMITTED PPM FRAGMENT** — the repo's own verified lowering of the realizer, NOT an
abstract compiler's output.  This is repair 1 of the header. -/
def ppm (P : RSInstance w) : PPMProg :=
  FormalRV.Descent.ExactShorPPM.lowerFlatN w 0 P.rots

/-- The fragment is a well-formed `PPMProg` — `ExactShorPPM.lowerFlatN_wf`, consumed. -/
theorem ppm_wf (P : RSInstance w) : PPMProg.wf P.ppm = true :=
  FormalRV.Descent.ExactShorPPM.lowerFlatN_wf P.rots w
    (fun r hr => (P.rots_axisOK r hr).toRotOKN)

/-- **★★ THE T-COUNT IS THE FRAGMENT'S OWN MAGIC BILL**, measured by the shared counter
`Resource.countMagicT` (`Resource/PPMCount.lean:63`).  No paper-local counter, and no declared
number that the emitted program does not pay. -/
theorem tcount_eq_ppm_magicT (P : RSInstance w) :
    FormalRV.Resource.countMagicT P.ppm = P.tcount :=
  FormalRV.Descent.ExactShorPPM.lowerFlatN_magicT w 0 P.rots

/-- **★★★ THE FRAGMENT IS TIED TO THE SYNTHESIZED OPERATOR, DENOTATIONALLY.**

The per-branch matrix of the emitted `PPMProg`, acting on the extended (data ⊗ magic-ancilla)
state, equals the branch scalar times the state whose DATA factor has been acted on by
`denoteSeq w P.rots` — the very operator `accurate` bounds.  This is
`ExactShorPPM.lowerFlatN_denote` instantiated at the contract's own side conditions; it is a
THEOREM, which is exactly what `DepthPrice.oneTCompiler_is_semantically_blind` shows an abstract
`CliffordTToPPMProgContract` can never give you. -/
theorem ppm_realizes_rots (P : RSInstance w) (ψ : Fin (2 ^ w) → ℂ) (ω : Nat → Bool) :
    (FormalRV.PauliRotation.progDenote
        (FormalRV.PauliRotation.ampsWidth w
          (FormalRV.Descent.ExactShorPPM.ancAmpsN P.rots)) ω [] P.ppm).mulVec
      (FormalRV.PauliRotation.stateOver
        (FormalRV.Descent.ExactShorPPM.ancAmpsN P.rots)
        (FormalRV.Descent.ExactShorPPM.ancAmpsN P.rots) w ψ)
      = FormalRV.Descent.ExactShorPPM.branchScalarN ω P.rots 0
        • FormalRV.PauliRotation.stateOver
            (FormalRV.Descent.ExactShorPPM.ancAmpsN P.rots)
            (FormalRV.Descent.ExactShorPPM.ancOutAmpsN ω P.rots 0) w
            ((denoteSeq w P.rots).mulVec ψ) :=
  FormalRV.Descent.ExactShorPPM.lowerFlatN_denote P.rots w ψ ω []
    (fun r hr => (P.rots_axisOK r hr).1)
    (fun r hr => (P.rots_axisOK r hr).2.1)
    (fun r hr => (P.rots_axisOK r hr).2.2.2)

/-! ### §1.1 What ONE instance buys. -/

/-- Every instance meets the information-theoretic floor `log₂(1/ε) ≤ tcount`.
(`DepthPrice.tcount_floor_iff_rsFloor`, reused.) -/
theorem tcount_ge_rsFloor (P : RSInstance w) :
    FormalRV.Descent.DepthPrice.rsFloor P.eps ≤ (P.tcount : ℝ) :=
  (FormalRV.Descent.DepthPrice.tcount_floor_iff_rsFloor P.eps_pos P.tcount).mp P.tcount_floor

/-- **★★ THE SANDWICH — `tcount` is tied to `eps` FROM BOTH SIDES**, and both sides bound the SAME
number, the depth-`≥ 3` count of the actual realizer.  This is repair 3 of the header: the floor is
`DepthPrice`'s, the ceiling is the Ross–Selinger contract, and `DepthPrice.rsFloor_antitone` makes
both monotone in `log₂(1/ε)`. -/
theorem tcount_sandwich (P : RSInstance w) :
    FormalRV.Descent.DepthPrice.rsFloor P.eps ≤ (P.tcount : ℝ)
      ∧ (P.tcount : ℝ) ≤ (P.rsK : ℝ) + 3 * FormalRV.Descent.DepthPrice.rsFloor P.eps :=
  ⟨P.tcount_ge_rsFloor, P.tcount_ceiling⟩

/-- **★★★ NO FREE LUNCH.**  Zero T gates forces `eps ≥ 1` — an accuracy so poor it says nothing
(two contractions are always within `2`).  This is what makes the contract a price. -/
theorem no_free_lunch (P : RSInstance w) (h : P.tcount = 0) : 1 ≤ P.eps := by
  have hf := P.tcount_floor
  rw [show tOf P.rots = P.tcount from rfl, h] at hf
  simpa using hf

/-- The quantitative form, uniform in `k`: accuracy better than `2^(−k)` strictly costs more than
`k` T gates. -/
theorem tcount_gt_of_eps_lt (P : RSInstance w) (k : Nat) (h : P.eps < 1 / (2 : ℝ) ^ k) :
    k < P.tcount := by
  by_contra hc
  have h1 : (1 : ℝ) / 2 ^ k ≤ 1 / 2 ^ P.tcount :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h2 := P.tcount_floor
  rw [show tOf P.rots = P.tcount from rfl] at h2
  linarith

/-- **★★★ THE ABSURD INSTANCE IS EXCLUDED, AND THE FRAGMENT CANNOT BE EMPTY.**

"Arbitrarily accurate synthesis at zero cost with an empty fragment" is not an instance: an empty
`PPMProg` has no magic, `tcount_eq_ppm_magicT` then forces `tcount = 0`, and `no_free_lunch` forces
`eps ≥ 1 > 10⁻¹⁰⁰`. -/
theorem absurd_instance_excluded (P : RSInstance w) :
    ¬ (P.eps ≤ 1 / 10 ^ 100 ∧ P.ppm = []) := by
  rintro ⟨heps, hppm⟩
  have h0 : P.tcount = 0 := by
    have h2 := P.tcount_eq_ppm_magicT
    rw [hppm] at h2
    simpa [FormalRV.Resource.countMagicT] using h2.symm
  have h1 := P.no_free_lunch h0
  have h2 : (1 : ℝ) / 10 ^ 100 < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by norm_num)
  linarith

/-- **★★ THE ANTI-DECORATION THEOREM.**  An instance advertising ANY informative accuracy
(`eps < 1`) must emit a NON-EMPTY realizer whose PPM fragment consumes at least one genuine `|T⟩`.
Combined with `rots_cliffordT` (`magicDepth ≤ 3`, so every consumed magic state IS a T state) this
is the exact sense in which the contract cannot be discharged by doing nothing — the failure mode
`DepthPrice`'s own §4 witnesses have, where the realizer is `SKIP`. -/
theorem rots_ne_nil_of_eps_lt_one (P : RSInstance w) (h : P.eps < 1) :
    P.rots ≠ [] ∧ 0 < P.tcount ∧ 0 < FormalRV.Resource.countMagicT P.ppm := by
  have hpos : 0 < P.tcount := by
    rcases Nat.eq_zero_or_pos P.tcount with h0 | hp
    · exact absurd (P.no_free_lunch h0) (by linarith)
    · exact hp
  refine ⟨?_, hpos, ?_⟩
  · intro hnil
    have : P.tcount = 0 := by rw [show P.tcount = tOf P.rots from rfl, hnil]; rfl
    omega
  · rw [P.tcount_eq_ppm_magicT]; exact hpos

/-- **THE REALIZER IS GENUINELY IN THE FOUR-ANGLE IR** — `rots_cliffordT` is not decoration: it is
equivalent to the realizer converting into the repo's existing `Rot` alphabet, by
`AngleDepth.toRots?_isSome_iff`.  So "Clifford+T output" names the SAME object the rest of the repo
calls Clifford+T. -/
theorem rots_convertible (P : RSInstance w) : (toRots? P.rots).isSome = true :=
  (toRots?_isSome_iff P.rots).mpr P.rots_cliffordT

/-- **AND THE FRAGMENT'S T-COUNT IS NOT AN UNDER-COUNT.**  `ExactShorPPM.deepMagicCount` — the
ledger of magic states consumed BEYOND the `useT`s — is ZERO on a Clifford+T realizer.  This is the
answer to `exactShorPPM_magic_is_not_all_T`: the synthesized program is where a true T-count
lives. -/
theorem deepMagicCount_rots (P : RSInstance w) :
    FormalRV.Descent.ExactShorPPM.deepMagicCount P.rots = 0 := by
  refine List.sum_eq_zero ?_
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  have := (magicDepth_le_iff P.rots 3).1 P.rots_cliffordT r hr
  omega

end RSInstance

/-! ## §2. THE SYNTHESIZED PROGRAM OF A LIST OF INSTANCES. -/

variable {w : Nat}

/-- **THE WHOLE SYNTHESIZED PROGRAM**, as one rotation sequence: the realizers concatenated in
program order.  Because each realizer is Clifford+T, so is the concatenation
(`rsRots_cliffordT`). -/
def rsRots (L : List (RSInstance w)) : List RotN := (L.map (fun P => P.rots)).flatten

/-- The EXACT object being approximated: the targets, in program order. -/
def rsTargets (L : List (RSInstance w)) : List RotN := L.map (fun P => P.target)

/-- The total T-count: the sum of the per-instance counts. -/
def rsTotalTCount (L : List (RSInstance w)) : Nat := (L.map (fun P => P.tcount)).sum

/-- The total error budget: the sum of the per-instance accuracies. -/
noncomputable def rsTotalEps (L : List (RSInstance w)) : ℝ := (L.map (fun P => P.eps)).sum

/-- The emitted `PPMProg` of the whole synthesized program. -/
def rsPPM (L : List (RSInstance w)) : PPMProg :=
  FormalRV.Descent.ExactShorPPM.lowerFlatN w 0 (rsRots L)

/-- Membership in the concatenated realizer means membership in SOME instance's realizer. -/
theorem mem_rsRots {L : List (RSInstance w)} {r : RotN} (hr : r ∈ rsRots L) :
    ∃ P ∈ L, r ∈ P.rots := by
  rw [rsRots, List.mem_flatten] at hr
  obtain ⟨rs, hrs, hr'⟩ := hr
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hrs
  exact ⟨P, hP, hr'⟩

/-- **★ THE WHOLE SYNTHESIZED PROGRAM IS CLIFFORD+T.**  No rotation deeper than `π/8` anywhere. -/
theorem rsRots_cliffordT (L : List (RSInstance w)) : magicDepth (rsRots L) ≤ 3 := by
  rw [magicDepth_le_iff]
  intro r hr
  obtain ⟨P, -, hr'⟩ := mem_rsRots hr
  exact (magicDepth_le_iff P.rots 3).1 P.rots_cliffordT r hr'

/-- **★★ AND THEREFORE ITS `countMagicT` IS THE WHOLE MAGIC BILL**, not an under-count:
`ExactShorPPM.deepMagicCount` — the ledger of consumed magic states that are NOT T states — is
ZERO on it.  Contrast `ExactShorPPM.exactShorPPM_magic_is_not_all_T`, where that ledger is strictly
positive.  This is the precise sense in which the T-count lives on the SYNTHESIZED program. -/
theorem rsRots_deepMagicCount_zero (L : List (RSInstance w)) :
    FormalRV.Descent.ExactShorPPM.deepMagicCount (rsRots L) = 0 := by
  refine List.sum_eq_zero ?_
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  have := (magicDepth_le_iff (rsRots L) 3).1 (rsRots_cliffordT L) r hr
  omega

/-- The whole synthesized program lowers to a well-formed `PPMProg`. -/
theorem rsPPM_wf (L : List (RSInstance w)) : PPMProg.wf (rsPPM L) = true := by
  refine FormalRV.Descent.ExactShorPPM.lowerFlatN_wf _ w ?_
  intro r hr
  obtain ⟨P, -, hr'⟩ := mem_rsRots hr
  exact (P.rots_axisOK r hr').toRotOKN

/-! ## §3. ★★★ THE COMPOSITION THEOREM — the reusable deliverable. -/

/-- **★★★ THE ERROR COMPOSES ADDITIVELY.**

Given one Ross–Selinger instance per deep rotation, the WHOLE synthesized program is within
`∑ᵢ εᵢ` of the exact rotation-layer product of the targets.  Not `length · max ε` — the actual sum
of the per-rotation accuracies, which is what makes §5's `εᵢ = ε/D` budget work.

Telescoping is `Descent/ApproxError.prod_dist_le`; `‖1‖ ≤ 1` is
`Descent/UnitaryNorm.norm_one_le_one`; the two `‖·‖ ≤ 1` families are §0's
`norm_denoteSeq_le_one` (synthesized side, a whole sequence per factor) and
`DepthPrice.norm_denote_le_one` (exact side).  NO norm hypothesis is assumed. -/
theorem rs_composition_error_le (L : List (RSInstance w)) :
    ‖denoteSeq w (rsRots L) - denoteSeq w (rsTargets L)‖ ≤ rsTotalEps L := by
  have hden : denoteSeq w (rsTargets L)
      = (L.reverse.map (fun P => denote w P.target)).prod := by
    rw [rsTargets, FormalRV.Descent.DepthPrice.denoteSeq_eq_prod_reverse, ← List.map_reverse,
      List.map_map]
    rfl
  rw [rsRots, denoteSeq_flatten_map, hden]
  refine le_trans (FormalRV.Descent.Approx.prod_dist_le
      FormalRV.Descent.UnitaryNorm.norm_one_le_one _ _ (by simp) ?_ ?_) ?_
  · intro U hU
    obtain ⟨P, -, rfl⟩ := List.mem_map.1 hU
    exact norm_denoteSeq_le_one w P.rots
  · intro V hV
    obtain ⟨P, -, rfl⟩ := List.mem_map.1 hV
    exact FormalRV.Descent.DepthPrice.norm_denote_le_one w P.target
  · have hb := zip_map_norm_sub_le_sum (fun P : RSInstance w => denoteSeq w P.rots)
      (fun P => denote w P.target) (fun P => P.eps) L.reverse (fun P _ => P.accurate)
    refine le_trans hb ?_
    rw [rsTotalEps, sum_map_reverse (fun P : RSInstance w => P.eps) L]

/-- **★★★ THE T-COUNT COMPOSES ADDITIVELY, AND IS PAID BY THE EMITTED PROGRAM.**

The whole synthesized program's `Resource.countMagicT` — the repo's shared PPM magic counter on the
ACTUAL `PPMProg` — is exactly the sum of the per-instance T-counts.  By
`rsRots_deepMagicCount_zero` this is the complete magic bill, not a floor. -/
theorem rsRots_magicT_eq_total (L : List (RSInstance w)) :
    FormalRV.Resource.countMagicT (rsPPM L) = rsTotalTCount L := by
  rw [rsPPM, FormalRV.Descent.ExactShorPPM.lowerFlatN_magicT, rsRots, countP_flatten_map]
  rfl

/-- **★★★ THE COMPOSITION CAPSTONE.**  Given one named RS instance per deep rotation:

1. the synthesized program is within `∑ᵢ εᵢ` of the EXACT rotation-layer product of the targets
   (the exact side carries no error term at all);
2. its total T-count, measured by the shared counter on the emitted `PPMProg`, is `∑ᵢ tcountᵢ`;
3. that count is the COMPLETE magic bill — `deepMagicCount = 0`, i.e. no non-`T` magic;
4. the emitted program is a well-formed `PPMProg`;
5. every instance meets the information-theoretic floor `log₂(1/εᵢ) ≤ tcountᵢ`.

⚠ Conditional on the supplied instances throughout: Ross–Selinger is NOT proved in this repo, so
clause 2 is "the T-count these contracts declare and their fragments pay", not "the T-count of
Clifford+T synthesis". -/
theorem rs_composition (L : List (RSInstance w)) :
    ‖denoteSeq w (rsRots L) - denoteSeq w (rsTargets L)‖ ≤ rsTotalEps L
    ∧ FormalRV.Resource.countMagicT (rsPPM L) = rsTotalTCount L
    ∧ FormalRV.Descent.ExactShorPPM.deepMagicCount (rsRots L) = 0
    ∧ PPMProg.wf (rsPPM L) = true
    ∧ (∀ P ∈ L, FormalRV.Descent.DepthPrice.rsFloor P.eps ≤ (P.tcount : ℝ)) :=
  ⟨rs_composition_error_le L, rsRots_magicT_eq_total L, rsRots_deepMagicCount_zero L,
    rsPPM_wf L, fun P _ => P.tcount_ge_rsFloor⟩

/-! ### §3.1 The state-level form.

`Descent/OpNormBridge` turns an operator-norm budget into an ℓ² STATE distance.  It is a one-line
consequence, and it is the form any downstream Born argument consumes. -/

/-- **★ THE COMPOSED BUDGET, AS A STATE DISTANCE.**  On any (sub)normalised input the synthesized
program's output is within `∑ᵢ εᵢ` of the exact one in ℓ².

⚠ This is NOT a success-probability bound: converting an `l2dist` into a probability is
`Shor/ApproxTransfer`'s job and is not done here. -/
theorem rs_composition_state_error_le (L : List (RSInstance w))
    (ψ : Matrix (Fin (2 ^ w)) (Fin 1) ℂ)
    (hψ : FormalRV.SQIRPort.ApproxTransfer.l2norm ψ ≤ 1) :
    FormalRV.SQIRPort.ApproxTransfer.l2dist (denoteSeq w (rsRots L) * ψ)
        (denoteSeq w (rsTargets L) * ψ) ≤ rsTotalEps L :=
  FormalRV.Descent.OpNormBridge.l2dist_mul_le_opNorm_of_le _ _ ψ _
    (rs_composition_error_le L) hψ

/-! ### §3.2 The MIXED program: free rungs stay, deep rungs are bought.

The real program interleaves free (depth `≤ 3`) and deep (depth `≥ 4`) rotations.  §3 above bounds
the deep sub-product; this section resynthesizes an ARBITRARY rotation list, leaving free rungs
untouched, and shows the error is charged per SYNTHESIZED rung only. -/

/-- The per-rotation replacement: a deep rotation goes to its instance's realizer, a free one stays
put. -/
def resynth (rsOf : RotN → RSInstance w) (r : RotN) : List RotN :=
  if FormalRV.Descent.DepthPrice.isDeep r then (rsOf r).rots else [r]

/-- The resynthesized program of a rotation list. -/
def resynthProgram (rsOf : RotN → RSInstance w) (rs : List RotN) : List RotN :=
  (rs.map (resynth rsOf)).flatten

theorem resynth_of_deep (rsOf : RotN → RSInstance w) {r : RotN}
    (h : FormalRV.Descent.DepthPrice.isDeep r = true) : resynth rsOf r = (rsOf r).rots := by
  unfold resynth; simp [h]

theorem resynth_of_free (rsOf : RotN → RSInstance w) {r : RotN}
    (h : FormalRV.Descent.DepthPrice.isDeep r = false) : resynth rsOf r = [r] := by
  unfold resynth; simp [h]

/-- **★★ THE MIXED ERROR BOUND.**  Free rungs are reproduced EXACTLY and contribute ZERO; each
deep rung contributes at most its instance's `eps`.  So the whole resynthesized program is within
`∑_{deep r} eps(r)` of the original — the error is charged per synthesized rung, not per rung.

`rs` is ABSTRACT: §4 instantiates it with the rotation list the real compiled Shor program
actually lowers. -/
theorem resynthProgram_error_le (rsOf : RotN → RSInstance w) (rs : List RotN)
    (htgt : ∀ r ∈ rs, FormalRV.Descent.DepthPrice.isDeep r = true → (rsOf r).target = r) :
    ‖denoteSeq w (resynthProgram rsOf rs) - denoteSeq w rs‖
      ≤ ((rs.filter FormalRV.Descent.DepthPrice.isDeep).map (fun r => (rsOf r).eps)).sum := by
  have hmem : ∀ r ∈ rs.reverse, r ∈ rs := by intro r hr; simpa using hr
  rw [resynthProgram, denoteSeq_flatten_map,
    FormalRV.Descent.DepthPrice.denoteSeq_eq_prod_reverse]
  refine le_trans (FormalRV.Descent.Approx.prod_dist_le
      FormalRV.Descent.UnitaryNorm.norm_one_le_one _ _ (by simp) ?_ ?_) ?_
  · intro U hU
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hU
    exact norm_denoteSeq_le_one w (resynth rsOf r)
  · intro V hV
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hV
    exact FormalRV.Descent.DepthPrice.norm_denote_le_one w r
  · have hb := zip_map_norm_sub_le_sum_filter FormalRV.Descent.DepthPrice.isDeep
      (fun r => denoteSeq w (resynth rsOf r)) (fun r => denote w r)
      (fun r => (rsOf r).eps) rs.reverse
      (fun r _ hp => by
        show denoteSeq w (resynth rsOf r) = denote w r
        rw [resynth_of_free rsOf hp, denoteSeq_singleton])
      (fun r hr hp => by
        show ‖denoteSeq w (resynth rsOf r) - denote w r‖ ≤ (rsOf r).eps
        rw [resynth_of_deep rsOf hp]
        have hacc := (rsOf r).accurate
        rw [htgt r (hmem r hr) hp] at hacc
        exact hacc)
    refine le_trans hb ?_
    rw [sum_map_filter_reverse FormalRV.Descent.DepthPrice.isDeep
      (fun r => (rsOf r).eps) rs]

/-! ### §3.3 The whole-program T-ledger, SPLIT honestly.

A free rung at depth EXACTLY 3 is already a `π/8` rotation and still consumes one `|T⟩`
(`DepthPrice.depth_three_is_a_T`).  So the resynthesized program's T-count is NOT the synthesis
bill alone; it is the synthesis bill PLUS the T states the program already owed.  Both halves are
named. -/

/-- The T states the program already owed: free rungs sitting at depth exactly 3. -/
def freeTCount (rs : List RotN) : Nat :=
  tOf (rs.filter (fun r => !FormalRV.Descent.DepthPrice.isDeep r))

/-- The SYNTHESIS bill: the per-instance T-counts of the deep rungs. -/
def synthTCount (rsOf : RotN → RSInstance w) (rs : List RotN) : Nat :=
  ((rs.filter FormalRV.Descent.DepthPrice.isDeep).map (fun r => (rsOf r).tcount)).sum

/-- **★★ THE WHOLE-PROGRAM T-LEDGER.**  The emitted program's `Resource.countMagicT` splits
EXACTLY into the T states the program already owed (free depth-3 rungs) and the Ross–Selinger
synthesis bill.  Nothing is double counted and nothing is dropped. -/
theorem resynthProgram_magicT (rsOf : RotN → RSInstance w) (rs : List RotN) :
    FormalRV.Resource.countMagicT
        (FormalRV.Descent.ExactShorPPM.lowerFlatN w 0 (resynthProgram rsOf rs))
      = freeTCount rs + synthTCount rsOf rs := by
  rw [FormalRV.Descent.ExactShorPPM.lowerFlatN_magicT, resynthProgram, countP_flatten_map]
  induction rs with
  | nil => rfl
  | cons r t ih =>
      have hf : freeTCount (r :: t)
          = (if FormalRV.Descent.DepthPrice.isDeep r then 0
              else (if 3 ≤ r.angle.exp then 1 else 0)) + freeTCount t := by
        unfold freeTCount tOf
        rw [List.filter_cons]
        cases hd : FormalRV.Descent.DepthPrice.isDeep r <;>
          simp [List.countP_cons, add_comm]
      have hs : synthTCount rsOf (r :: t)
          = (if FormalRV.Descent.DepthPrice.isDeep r then (rsOf r).tcount else 0)
            + synthTCount rsOf t := by
        unfold synthTCount
        rw [List.filter_cons]
        cases hd : FormalRV.Descent.DepthPrice.isDeep r <;> simp
      have hhead : (resynth rsOf r).countP (fun x => decide (3 ≤ x.angle.exp))
          = (if FormalRV.Descent.DepthPrice.isDeep r then (rsOf r).tcount
              else (if 3 ≤ r.angle.exp then 1 else 0)) := by
        cases hd : FormalRV.Descent.DepthPrice.isDeep r
        · rw [resynth_of_free rsOf hd]
          simp [List.countP_cons]
        · rw [resynth_of_deep rsOf hd]
          simp [RSInstance.tcount, tOf]
      rw [List.map_cons, List.sum_cons, hhead, hf, hs, ih]
      split_ifs <;> omega

/-! ## §4. ★★★ THE DEEP-ROTATION COUNT OF THE REAL PROGRAM, PARAMETRIC.

How many Ross–Selinger instances the real compiled Shor program needs.  `DepthPrice.deepCount` is
reused verbatim; it is a rung COUNT, never a T-count. -/

open FormalRV.Descent.DepthPrice (isDeep deepCount)

theorem deepCount_append (rs ss : List RotN) :
    deepCount (rs ++ ss) = deepCount rs + deepCount ss :=
  List.countP_append

/-- **THE FOUR-ANGLE IR CONTRIBUTES NOTHING.**  Anything embedded by `ofRot` has depth `≤ 3`
(`AngleDepth.ofRAngle_exp_le_three`), so it needs no synthesis at all. -/
theorem deepCount_ofRot_map (L : List Rot) : deepCount (L.map ofRot) = 0 := by
  rw [deepCount, List.countP_eq_zero]
  intro r hr
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hr
  have h := ofRAngle_exp_le_three s.angle
  show ¬ (isDeep (ofRot s) = true)
  simp only [isDeep, decide_eq_true_eq, ofRot]
  omega

/-- **A LADDER RUNG IS DEEP EXACTLY FROM DISTANCE 2 ON**, and then all THREE of its rotations are.
The `d + 2` exponent of `ExactQFTInPPM.cpRungRots` is the whole content: `d = 1` is `π/8`, the last
angle the four-angle IR names. -/
theorem deepCount_cpRungRots (d x y : Nat) :
    deepCount (cpRungRots d x y) = if 2 ≤ d then 3 else 0 := by
  by_cases h : 2 ≤ d <;> simp [deepCount, cpRungRots, isDeep, h]

/-- All rungs from a base at distance `≥ 2` are deep: three rotations each. -/
theorem sum_deep_from_base (t : Nat) :
    ∀ (len s : Nat), t + 2 ≤ s →
      ((List.range' s len).map (fun k => deepCount (cpRungRots (k - t) t k))).sum = 3 * len := by
  intro len
  induction len with
  | zero => intro s _; simp
  | succ n ih =>
      intro s hs
      rw [List.range'_succ, List.map_cons, List.sum_cons, ih (s + 1) (by omega),
        deepCount_cpRungRots, if_pos (by omega)]
      ring

/-- **★ ONE TARGET'S LADDER.**  Of its `n − t − 1` rungs (distances `1 … n−1−t`) all but the
nearest-neighbour one is deep, at three rotations each. -/
theorem deepCount_cpLadderRots (n t : Nat) :
    deepCount (cpLadderRots n t) = 3 * (n - t - 2) := by
  have hcount : deepCount (cpLadderRots n t)
      = ((List.range' (t + 1) (n - (t + 1))).map
          (fun k => deepCount (cpRungRots (k - t) t k))).sum := by
    show ((List.range' (t + 1) (n - (t + 1))).flatMap
        (fun k => cpRungRots (k - t) t k)).countP isDeep = _
    rw [List.flatMap_def]
    exact countP_flatten_map isDeep _ _
  rw [hcount]
  rcases Nat.eq_zero_or_pos (n - (t + 1)) with h0 | hp
  · rw [h0]
    simp only [List.range'_zero, List.map_nil, List.sum_nil]
    omega
  · obtain ⟨q, hq⟩ : ∃ q, n - (t + 1) = q + 1 := ⟨n - (t + 1) - 1, by omega⟩
    rw [hq, List.range'_succ, List.map_cons, List.sum_cons,
      sum_deep_from_base t q (t + 1 + 1) (by omega), deepCount_cpRungRots,
      if_neg (by omega : ¬ (2 ≤ t + 1 - t))]
    omega

theorem deepCount_hRots (t : Nat) : deepCount (hRots t) = 0 :=
  deepCount_ofRot_map _

theorem deepCount_exactLadderRots (n t : Nat) :
    deepCount (exactLadderRots n t) = 3 * (n - t - 2) := by
  rw [exactLadderRots, deepCount_append, deepCount_cpLadderRots, deepCount_hRots]
  omega

/-- The countdown accumulates one ladder per target. -/
theorem deepCount_exactCountdownRots (n : Nat) :
    ∀ k, deepCount (exactCountdownRots n k) = 3 * (∑ t ∈ Finset.range k, (n - t - 2)) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      show deepCount (exactLadderRots n k ++ exactCountdownRots n k) = _
      rw [deepCount_append, deepCount_exactLadderRots, ih, Finset.sum_range_succ]
      ring

/-- The truncated Gauss sum behind the closed form: `∑_{t<m} (m − t − 2) = (m−1)(m−2)/2`, stated
division-free. -/
theorem two_mul_sum_range_sub_two :
    ∀ m : Nat, 2 * (∑ t ∈ Finset.range m, (m - t - 2)) = (m - 1) * (m - 2)
  | 0 => by simp
  | M + 1 => by
      have hrefl : (∑ t ∈ Finset.range (M + 1), (M + 1 - t - 2))
          = ∑ j ∈ Finset.range (M + 1), (j - 1) := by
        rw [← Finset.sum_range_reflect (fun j => j - 1) (M + 1)]
        refine Finset.sum_congr rfl ?_
        intro t ht
        simp only [Finset.mem_range] at ht
        omega
      have hshift : (∑ j ∈ Finset.range (M + 1), (j - 1)) = ∑ i ∈ Finset.range M, i := by
        rw [Finset.sum_range_succ' (fun j => j - 1) M]
        simp
      have hgauss : (∑ i ∈ Finset.range M, i) * 2 = M * (M - 1) :=
        Finset.sum_range_id_mul_two M
      have h1 : M + 1 - 1 = M := by omega
      have h2 : M + 1 - 2 = M - 1 := by omega
      rw [hrefl, hshift, h1, h2, ← hgauss]
      ring

/-- **★★★ THE DEEP-ROTATION COUNT OF THE EXACT INVERSE QFT, PARAMETRIC IN THE WIDTH.**

`2 · deepCount (exactIQFTRots m) = 3·(m−1)·(m−2)` — three rotations for each of the
`(m−1)(m−2)/2` wire pairs at distance `≥ 2`.  Division-free, and true at EVERY `m` (both sides
vanish for `m ≤ 2`, which is exactly `ExactQFTInPPM.exactIQFT_in_RAngle_iff`'s threshold: at
`m ≤ 2` the exact ladder still lives in the four-angle IR and needs no synthesis at all).

⚠ A RUNG count, not a T-count: it is the number of Ross–Selinger instances the program needs, one
per rotation the four-angle IR cannot name. -/
theorem two_mul_deepCount_exactIQFTRots (m : Nat) :
    2 * deepCount (exactIQFTRots m) = 3 * ((m - 1) * (m - 2)) := by
  rw [exactIQFTRots, deepCount_exactCountdownRots]
  have h := two_mul_sum_range_sub_two m
  omega

/-- The bit-reversal SWAP cascade is Clifford: ZERO deep rotations.  (The depth-side counterpart of
`ExactQFTFull.magicDepth_bitRevCascadeRots_le`.) -/
theorem deepCount_bitRevCascadeRots (m : Nat) : deepCount (bitRevCascadeRots m) = 0 :=
  deepCount_ofRot_map _

/-- **★ THE SWAP-INCLUSIVE INVERSE QFT COSTS NO MORE SYNTHESIS THAN THE SWAP-FREE ONE.**  Fixing
the bit-reversal frame is free in synthesis, exactly as it is free in depth. -/
theorem deepCount_exactIQFTRotsFull (m : Nat) :
    deepCount (exactIQFTRotsFull m) = deepCount (exactIQFTRots m) := by
  rw [exactIQFTRotsFull, deepCount_append, deepCount_bitRevCascadeRots]
  omega

/-- **★★ THE H LAYER AND THE ORACLE NEED NO SYNTHESIS, AT ANY ORACLE.**  Both enter
`ExactShorPPM.exactQpeRotsN` through `ofRot`, so ALL the deep rotations of the real compiled
program's rotation list are the exact inverse QFT's.  Parametric in the oracle: the count does not
depend on it. -/
theorem deepCount_exactQpeRotsN (k : Nat) (oracle : List Rot) :
    deepCount (FormalRV.Descent.ExactShorPPM.exactQpeRotsN k oracle)
      = deepCount (exactIQFTRots k) := by
  rw [FormalRV.Descent.ExactShorPPM.exactQpeRotsN, deepCount_append, deepCount_append,
    deepCount_ofRot_map, deepCount_ofRot_map]
  omega

/-- **★★★ THE SIZE OF THE ROSS–SELINGER BILL FOR THE REAL COMPILED SHOR PROGRAM.**

`ExactShorPPM.exactShorPPM n k m anc g` lowers exactly the list
`exactQpeRotsN (k+1) (gateRots g)`, whose deep rotations number `3·k·(k−1)/2` — stated
division-free — for EVERY oracle `g`, EVERY register width and EVERY sweep.  That is how many
`RSInstance`s §3's composition needs, and `resynthProgram_error_le` /
`resynthProgram_magicT` are what it buys.

⚠ Still a RUNG count.  With one instance each at accuracy `ε/D`, §5 turns it into the error and
T-count budget. -/
theorem two_mul_deepCount_exactShorProgramRots (k : Nat) (g : FormalRV.Framework.Gate) :
    2 * deepCount (FormalRV.Descent.ExactShorPPM.exactQpeRotsN (k + 1)
        (FormalRV.PauliRotation.gateRots g))
      = 3 * (k * (k - 1)) := by
  rw [deepCount_exactQpeRotsN]
  have h := two_mul_deepCount_exactIQFTRots (k + 1)
  simpa using h

/-! ## §5. THE ASYMPTOTIC SHAPE, HONESTLY.

Split the budget evenly: `D` deep rotations, each bought at `ε/D`.  Then the total error is `≤ ε`
and the total T-count is `≤ D·(K + 3·log₂(D/ε))`.

Stated over `Real.logb 2` — the RS ceiling is a real-number bound, and a `ℕ`-valued `Nat.log2`
would floor it in the WRONG direction for an upper bound.  `DepthPrice.rsFloor` is reused for
`log₂(1/·)` rather than a rival name introduced. -/

/-- `log₂(1/(ε/D)) = log₂(D/ε)`, the only rewriting the budget needs.  Unconditional: at `ε = 0` or
`D = 0` both sides are `Real.logb 2 0`. -/
theorem rsFloor_div (eps D : ℝ) :
    FormalRV.Descent.DepthPrice.rsFloor (eps / D) = Real.logb 2 (D / eps) := by
  rw [FormalRV.Descent.DepthPrice.rsFloor, one_div_div]

/-- **★★★ THE UNIFORM ROSS–SELINGER BUDGET.**

`D = L.length > 0` deep rotations, each supplied with an instance at accuracy `ε/D` and RS constant
at most `K`.  Then:

1. the whole synthesized program is within `ε` of the exact rotation-layer product of the targets;
2. its total T-count — the shared counter on the emitted `PPMProg`, and the COMPLETE magic bill by
   `rsRots_deepMagicCount_zero` — is at most `D·(K + 3·log₂(D/ε))`.

⚠⚠ CONDITIONAL ON THE SUPPLIED INSTANCES.  Ross–Selinger is a named contract in this repo, not a
theorem: clause 2 is the bound the contracts DECLARE (and whose fragments pay it), not a proof that
Clifford+T synthesis achieves it.  The `Θ(D log(1/ε))` shape is RS's, and the citation is RS. -/
theorem rs_uniform_budget (L : List (RSInstance w)) (eps K : ℝ)
    (hlen : 0 < L.length)
    (heps : ∀ P ∈ L, P.eps = eps / (L.length : ℝ))
    (hK : ∀ P ∈ L, (P.rsK : ℝ) ≤ K) :
    ‖denoteSeq w (rsRots L) - denoteSeq w (rsTargets L)‖ ≤ eps
    ∧ ((FormalRV.Resource.countMagicT (rsPPM L) : ℝ))
        ≤ (L.length : ℝ) * (K + 3 * Real.logb 2 ((L.length : ℝ) / eps)) := by
  have hD : (0 : ℝ) < (L.length : ℝ) := by positivity
  have hDne : ((L.length : ℝ)) ≠ 0 := ne_of_gt hD
  refine ⟨?_, ?_⟩
  · refine le_trans (rs_composition_error_le L) (le_of_eq ?_)
    rw [rsTotalEps, sum_map_const (fun P : RSInstance w => P.eps) (eps / (L.length : ℝ)) L heps]
    field_simp
  · rw [rsRots_magicT_eq_total, rsTotalTCount, cast_sum_map]
    refine sum_le_length_mul _ _ L ?_
    intro P hP
    have h1 := P.tcount_ceiling
    rw [heps P hP, rsFloor_div] at h1
    have h2 := hK P hP
    linarith

/-! ## §6. NON-DEGENERATE INHABITATION.

`#verify_clean` checks axioms, not satisfiability.  This section exhibits an instance at a
GENUINELY DEEP target with a GENUINELY NON-TRIVIAL realizer — one real `π/8` rotation, one real
`|T⟩` in the emitted fragment, accuracy `1/2 < 1` so the floor bites and
`rots_ne_nil_of_eps_lt_one` applies. -/

/-- The realizer of §6: the single `π/8` `Z`-rotation on wire 0 — the deepest angle the four-angle
IR names, hence a genuine Clifford+T circuit consuming exactly one `|T⟩`. -/
def demoSynthRot : RotN := ⟨false, ⟨3⟩, [⟨0, PKind.z⟩]⟩

theorem demoSynthRot_theta : demoSynthRot.theta = Real.pi / 8 := by
  show (if false = true then -(⟨3⟩ : RAngleN).val else (⟨3⟩ : RAngleN).val) = _
  norm_num [RAngleN.val]

theorem denote_demoSynthRot (n : Nat) :
    denote n demoSynthRot
      = rotOf (Real.pi / 8) (axisMat n FormalRV.Descent.DepthPrice.demoDeepTarget.axis) := by
  rw [denote_def, demoSynthRot_theta]
  rfl

theorem denote_demoDeepTarget (n : Nat) :
    denote n FormalRV.Descent.DepthPrice.demoDeepTarget
      = rotOf (Real.pi / 16) (axisMat n FormalRV.Descent.DepthPrice.demoDeepTarget.axis) := by
  rw [denote_def, FormalRV.Descent.DepthPrice.demoDeepTarget_theta]

/-- **★★ A REAL ACCURACY BOUND FOR A REAL REALIZER.**  The `π/8` rotation is within `1/2` of the
`π/16` rotation, at EVERY width.

Proved from the MERGE LAW `rotOf_mul_same` (`PauliRotation/Semantics/Core.lean:78`) —
`R(π/8) = R(π/16)·R(π/16)`, so the difference is `R(π/16)·(R(π/16) − 1)` — plus contractivity
(`DepthPrice.norm_denote_le_one`) and `DepthPrice.identity_approximates_pi16`.  Nothing about the
angles is asserted numerically beyond what those two already prove.

⚠ `1/2` is a CRUDE accuracy.  This is a satisfiability witness for the contract's fields, not a
Ross–Selinger synthesizer. -/
theorem pi8_approximates_pi16 (n : Nat) :
    ‖denote n demoSynthRot - denote n FormalRV.Descent.DepthPrice.demoDeepTarget‖ ≤ 1 / 2 := by
  set M := axisMat n FormalRV.Descent.DepthPrice.demoDeepTarget.axis with hMdef
  have hinv : M * M = 1 := axisMat_mul_self n _
  have hsplit : rotOf (Real.pi / 8) M - rotOf (Real.pi / 16) M
      = rotOf (Real.pi / 16) M * (rotOf (Real.pi / 16) M - 1) := by
    rw [Matrix.mul_sub, rotOf_mul_same hinv, mul_one,
      show Real.pi / 16 + Real.pi / 16 = Real.pi / 8 from by ring]
  have h1 : ‖rotOf (Real.pi / 16) M‖ ≤ 1 := by
    rw [hMdef, ← denote_demoDeepTarget n]
    exact FormalRV.Descent.DepthPrice.norm_denote_le_one n _
  have h2 : ‖rotOf (Real.pi / 16) M - (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ 1 / 2 := by
    rw [norm_sub_rev, hMdef, ← denote_demoDeepTarget n]
    exact FormalRV.Descent.DepthPrice.identity_approximates_pi16 n
  rw [denote_demoSynthRot, denote_demoDeepTarget, ← hMdef, hsplit]
  refine le_trans (norm_mul_le _ _) ?_
  nlinarith [norm_nonneg (rotOf (Real.pi / 16) M - (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)),
    norm_nonneg (rotOf (Real.pi / 16) M)]

theorem tOf_demoSynth : tOf [demoSynthRot] = 1 := by decide

theorem rsFloor_half : FormalRV.Descent.DepthPrice.rsFloor (1 / 2) = 1 := by
  rw [FormalRV.Descent.DepthPrice.rsFloor, show (1 : ℝ) / (1 / 2) = 2 from by norm_num]
  simp

theorem axisOK_demoSynthRot {w : Nat} (hw : 1 ≤ w) :
    FormalRV.Descent.ExactShorPPM.AxisOK w demoSynthRot := by
  refine ⟨rfl, by simpa using hw, by simp [demoSynthRot], ?_⟩
  intro f hf
  simp only [demoSynthRot, List.mem_singleton] at hf
  exact Or.inl (by rw [hf])

/-- **★★★ A NON-DEGENERATE ROSS–SELINGER INSTANCE, WITH NO HYPOTHESES.**

Target `π/16` (depth 4, provably outside the four-angle IR by
`DepthPrice.demoDeepTarget_not_RAngle`), realizer ONE real `π/8` rotation, accuracy `1/2 < 1` so
`no_free_lunch` is not what discharges the floor, T-count `1` — and that `1` is EXACTLY
`Resource.countMagicT` of the emitted `PPMProg`, which is well formed.  So every theorem of §1–§3
applies to a non-empty class of instances, and none of them is vacuous.

Contrast `DepthPrice.synthesisPrice_at_depth_four`, whose realizer is `SKIP` and whose compiler is
`oneTCompiler`: here the realizer really rotates and the fragment really pays. -/
theorem rsInstance_witness :
    ∃ P : RSInstance 1,
      P.target = FormalRV.Descent.DepthPrice.demoDeepTarget
      ∧ 4 ≤ P.target.angle.exp
      ∧ P.eps = 1 / 2
      ∧ P.tcount = 1
      ∧ P.rots = [demoSynthRot]
      ∧ FormalRV.Resource.countMagicT P.ppm = 1
      ∧ PPMProg.wf P.ppm = true := by
  refine ⟨{ target := FormalRV.Descent.DepthPrice.demoDeepTarget
          , target_fits := by decide
          , target_deep := by decide
          , rots := [demoSynthRot]
          , rots_cliffordT := by decide
          , rots_axisOK := by
              intro r hr
              rw [List.mem_singleton.1 hr]
              exact axisOK_demoSynthRot (by norm_num)
          , eps := 1 / 2
          , eps_pos := by norm_num
          , accurate := by
              rw [denoteSeq_singleton]
              exact pi8_approximates_pi16 1
          , tcount_floor := by rw [tOf_demoSynth]; norm_num
          , rsK := 0
          , tcount_ceiling := by
              rw [tOf_demoSynth, rsFloor_half]
              norm_num }, rfl, by decide, rfl, tOf_demoSynth, rfl, ?_, ?_⟩
  · show FormalRV.Resource.countMagicT
        (FormalRV.Descent.ExactShorPPM.lowerFlatN 1 0 [demoSynthRot]) = 1
    rw [FormalRV.Descent.ExactShorPPM.lowerFlatN_magicT]
    decide
  · show PPMProg.wf (FormalRV.Descent.ExactShorPPM.lowerFlatN 1 0 [demoSynthRot]) = true
    exact FormalRV.Descent.ExactShorPPM.lowerFlatN_wf _ 1
      (fun r hr => (axisOK_demoSynthRot (w := 1) (by norm_num)).toRotOKN
        |> fun h => by rw [List.mem_singleton.1 hr]; exact h)

/-- **ANCILLA-ASSISTED SYNTHESIS IS ALLOWED, NON-VACUOUSLY.**  The same instance at width `2` with
a width-`1` target: the realizer may act on the spare wire, and because `accurate` compares
FULL-WIDTH operators, an ancilla-using realizer is forced to return it clean.  (`lowerFlatN`
additionally allocates magic ancillas ABOVE `w`, counted by `ExactShorPPM.ancAmpsN`.) -/
theorem rsInstance_ancilla :
    ∃ P : RSInstance 2,
      P.target = FormalRV.Descent.DepthPrice.demoDeepTarget
      ∧ P.target.width = 1
      ∧ P.target.width < 2
      ∧ P.eps = 1 / 2
      ∧ P.tcount = 1 := by
  refine ⟨{ target := FormalRV.Descent.DepthPrice.demoDeepTarget
          , target_fits := by decide
          , target_deep := by decide
          , rots := [demoSynthRot]
          , rots_cliffordT := by decide
          , rots_axisOK := by
              intro r hr
              rw [List.mem_singleton.1 hr]
              exact axisOK_demoSynthRot (by norm_num)
          , eps := 1 / 2
          , eps_pos := by norm_num
          , accurate := by
              rw [denoteSeq_singleton]
              exact pi8_approximates_pi16 2
          , tcount_floor := by rw [tOf_demoSynth]; norm_num
          , rsK := 0
          , tcount_ceiling := by
              rw [tOf_demoSynth, rsFloor_half]
              norm_num }, rfl, by decide, by decide, rfl, tOf_demoSynth⟩

/-- **★★ THE COMPOSITION CAPSTONE HOLDS OF A REAL, NON-EMPTY LADDER — UNCONDITIONALLY.**  Every
hypothesis of `rs_composition` is jointly satisfiable on a one-instance ladder whose single target
genuinely needs synthesis, at `eps = 1/2` and total T-count `1`. -/
theorem rs_composition_witness :
    ∃ L : List (RSInstance 1),
      L.length = 1
      ∧ ‖denoteSeq 1 (rsRots L) - denoteSeq 1 (rsTargets L)‖ ≤ rsTotalEps L
      ∧ rsTotalEps L = 1 / 2
      ∧ FormalRV.Resource.countMagicT (rsPPM L) = 1
      ∧ FormalRV.Descent.ExactShorPPM.deepMagicCount (rsRots L) = 0
      ∧ PPMProg.wf (rsPPM L) = true := by
  obtain ⟨P, -, -, heps, htc, -, -, -⟩ := rsInstance_witness
  obtain ⟨h1, h2, h3, h4, -⟩ := rs_composition [P]
  refine ⟨[P], rfl, h1, ?_, ?_, h3, h4⟩
  · rw [rsTotalEps]; simpa using heps
  · rw [h2, rsTotalTCount]; simpa using htc

/-! ### §6.1 Decidable guards on the §4 count, with adjacent-band negative controls.

Per the repo's guard discipline: the oracle (`isDeep`) is tied to the real-valued statement by
`DepthPrice.isDeep_iff` / `not_isDeep_iff`, and every band assertion below is paired with the
adjacent band.  `m = 2` is the negative control for `m = 3` (the synthesis threshold), and the H
layer / oracle guards are the negative control for the claim that ALL deep rotations are the
QFT's. -/

private def zAt (q : Nat) : PauliProduct := [⟨q, PKind.z⟩]

-- the threshold: m ≤ 2 needs NO synthesis, m = 3 needs exactly one rung (three rotations)
#guard deepCount (exactIQFTRots 1) == 0
#guard deepCount (exactIQFTRots 2) == 0
#guard deepCount (exactIQFTRots 3) == 3
#guard deepCount (exactIQFTRots 4) == 9
#guard deepCount (exactIQFTRots 5) == 18
#guard deepCount (exactIQFTRots 8) == 63
-- the closed form, checked against the object
#guard 2 * deepCount (exactIQFTRots 8) == 3 * (7 * 6)
#guard 2 * deepCount (exactIQFTRots 5) == 3 * (4 * 3)
-- the bit-reversal cascade is free; the swap-inclusive ladder costs the same
#guard deepCount (bitRevCascadeRots 8) == 0
#guard deepCount (exactIQFTRotsFull 8) == 63
-- the rung threshold itself, on BOTH adjacent distances
#guard deepCount (cpRungRots 1 0 1) == 0
#guard deepCount (cpRungRots 2 0 2) == 3
-- ★ THE REAL PROGRAM, at the repo's own N = 15 witness object: 63 instances needed, and the
-- ORACLE contributes NONE of them (the negative control for "all deep rotations are the QFT's").
#guard deepCount (FormalRV.Descent.ExactShorPPM.exactQpeRotsN 8
  (FormalRV.PauliRotation.gateRots FormalRV.Descent.ExactShorPPM.demoOracle15)) == 63
#guard deepCount ((FormalRV.PauliRotation.gateRots
  FormalRV.Descent.ExactShorPPM.demoOracle15).map ofRot) == 0
#guard 2 * 63 == 3 * (7 * 6)
#guard tOf [demoSynthRot] == 1
-- ⚠ NEGATIVE CONTROL ON `tOf` ITSELF: it counts depth-`≥ 3` rotations, so on a DEEP rotation it
-- returns 1 while the lowering actually consumes `exp − 2` magic states.  That is exactly why
-- `RSInstance.rots_cliffordT` is a field: `tOf` is a T-count only under `magicDepth ≤ 3`.
#guard tOf [FormalRV.Descent.DepthPrice.demoDeepTarget] == 1
#guard FormalRV.Descent.ExactShorPPM.deepMagicCount [demoSynthRot] == 0
#guard FormalRV.Descent.ExactShorPPM.deepMagicCount
  [FormalRV.Descent.DepthPrice.demoDeepTarget] == 1

/-- The guarded count as a kernel-decided proposition, with the negative control (`m = 2`, zero
priced rungs) beside the positive ones. -/
theorem deepCount_boundary_witness :
    deepCount (exactIQFTRots 2) = 0
    ∧ deepCount (exactIQFTRots 3) = 3
    ∧ deepCount (exactIQFTRots 8) = 63
    ∧ deepCount (exactIQFTRotsFull 8) = 63
    ∧ deepCount (bitRevCascadeRots 8) = 0
    ∧ deepCount (FormalRV.Descent.ExactShorPPM.exactQpeRotsN 8
        (FormalRV.PauliRotation.gateRots FormalRV.Descent.ExactShorPPM.demoOracle15)) = 63 := by
  decide

/-! ## §7. Axiom-cleanliness gates. -/

#verify_clean FormalRV.Descent.RossSelinger.denoteSeq_singleton
#verify_clean FormalRV.Descent.RossSelinger.norm_denoteSeq_le_one
#verify_clean FormalRV.Descent.RossSelinger.denoteSeq_flatten_map
#verify_clean FormalRV.Descent.RossSelinger.zip_map_norm_sub_le_sum
#verify_clean FormalRV.Descent.RossSelinger.zip_map_norm_sub_le_sum_filter
#verify_clean FormalRV.Descent.RossSelinger.countP_flatten_map
#verify_clean FormalRV.Descent.RossSelinger.cast_sum_map
#verify_clean FormalRV.Descent.RossSelinger.sum_map_filter_const
#verify_clean FormalRV.Descent.RossSelinger.sum_map_reverse
#verify_clean FormalRV.Descent.RossSelinger.sum_map_filter_reverse
#verify_clean FormalRV.Descent.RossSelinger.sum_le_length_mul
#verify_clean FormalRV.Descent.RossSelinger.sum_map_const
#verify_clean FormalRV.Descent.RossSelinger.RSInstance.ppm_wf
#verify_clean FormalRV.Descent.RossSelinger.RSInstance.tcount_eq_ppm_magicT
#verify_clean FormalRV.Descent.RossSelinger.RSInstance.ppm_realizes_rots
#verify_clean FormalRV.Descent.RossSelinger.RSInstance.tcount_ge_rsFloor
#verify_clean FormalRV.Descent.RossSelinger.RSInstance.tcount_sandwich
#verify_clean FormalRV.Descent.RossSelinger.RSInstance.no_free_lunch
#verify_clean FormalRV.Descent.RossSelinger.RSInstance.tcount_gt_of_eps_lt
#verify_clean FormalRV.Descent.RossSelinger.RSInstance.absurd_instance_excluded
#verify_clean FormalRV.Descent.RossSelinger.RSInstance.rots_ne_nil_of_eps_lt_one
#verify_clean FormalRV.Descent.RossSelinger.RSInstance.rots_convertible
#verify_clean FormalRV.Descent.RossSelinger.RSInstance.deepMagicCount_rots
#verify_clean FormalRV.Descent.RossSelinger.mem_rsRots
#verify_clean FormalRV.Descent.RossSelinger.rsRots_cliffordT
#verify_clean FormalRV.Descent.RossSelinger.rsRots_deepMagicCount_zero
#verify_clean FormalRV.Descent.RossSelinger.rsPPM_wf
#verify_clean FormalRV.Descent.RossSelinger.rs_composition_error_le
#verify_clean FormalRV.Descent.RossSelinger.rsRots_magicT_eq_total
#verify_clean FormalRV.Descent.RossSelinger.rs_composition
#verify_clean FormalRV.Descent.RossSelinger.rs_composition_state_error_le
#verify_clean FormalRV.Descent.RossSelinger.resynth_of_deep
#verify_clean FormalRV.Descent.RossSelinger.resynth_of_free
#verify_clean FormalRV.Descent.RossSelinger.resynthProgram_error_le
#verify_clean FormalRV.Descent.RossSelinger.resynthProgram_magicT
#verify_clean FormalRV.Descent.RossSelinger.deepCount_append
#verify_clean FormalRV.Descent.RossSelinger.deepCount_ofRot_map
#verify_clean FormalRV.Descent.RossSelinger.deepCount_cpRungRots
#verify_clean FormalRV.Descent.RossSelinger.sum_deep_from_base
#verify_clean FormalRV.Descent.RossSelinger.deepCount_cpLadderRots
#verify_clean FormalRV.Descent.RossSelinger.deepCount_hRots
#verify_clean FormalRV.Descent.RossSelinger.deepCount_exactLadderRots
#verify_clean FormalRV.Descent.RossSelinger.deepCount_exactCountdownRots
#verify_clean FormalRV.Descent.RossSelinger.two_mul_sum_range_sub_two
#verify_clean FormalRV.Descent.RossSelinger.two_mul_deepCount_exactIQFTRots
#verify_clean FormalRV.Descent.RossSelinger.deepCount_bitRevCascadeRots
#verify_clean FormalRV.Descent.RossSelinger.deepCount_exactIQFTRotsFull
#verify_clean FormalRV.Descent.RossSelinger.deepCount_exactQpeRotsN
#verify_clean FormalRV.Descent.RossSelinger.two_mul_deepCount_exactShorProgramRots
#verify_clean FormalRV.Descent.RossSelinger.rsFloor_div
#verify_clean FormalRV.Descent.RossSelinger.rs_uniform_budget
#verify_clean FormalRV.Descent.RossSelinger.demoSynthRot_theta
#verify_clean FormalRV.Descent.RossSelinger.denote_demoSynthRot
#verify_clean FormalRV.Descent.RossSelinger.denote_demoDeepTarget
#verify_clean FormalRV.Descent.RossSelinger.pi8_approximates_pi16
#verify_clean FormalRV.Descent.RossSelinger.tOf_demoSynth
#verify_clean FormalRV.Descent.RossSelinger.rsFloor_half
#verify_clean FormalRV.Descent.RossSelinger.axisOK_demoSynthRot
#verify_clean FormalRV.Descent.RossSelinger.rsInstance_witness
#verify_clean FormalRV.Descent.RossSelinger.rsInstance_ancilla
#verify_clean FormalRV.Descent.RossSelinger.rs_composition_witness
#verify_clean FormalRV.Descent.RossSelinger.deepCount_boundary_witness

end FormalRV.Descent.RossSelinger
