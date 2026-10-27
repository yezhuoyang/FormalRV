/-
  FormalRV.QParamSpec.QParamBridge — **THE UNIQUE INTERFACE: THE LANES' READ-OFFS *ARE* THE CORE'S.**

  `FormalRV/QParamSpec/QParamMeaning.lean` defines ONE Born read-off, `bandReadsProb`, built from the
  SAME `bandProj` a `ket` denotes.  But the tree already had TWO more, written independently:

    * `FormalRV.Examples.Grover.Spec.readsProb dim rec n s ρ  =  tr (recProj dim rec n s * ρ)`
    * `FormalRV.Examples.DJ.Spec.probAllRecordsZero dim ρ rec n = (tr (recProj dim rec n * ρ * Pᴴ)).re`

  over two DIFFERENT `recProj`s, in two files, with different types (ℂ vs ℝ) and different formulas
  (`tr(Pρ)` vs `tr(PρPᴴ)`).  They agree — but nothing SAID so, and "they obviously agree" is how a
  tree ends up with sixteen semantics.  This file is the saying.

  ★ WHY A SEPARATE FILE.  The core must not import the lanes (that is the wrong dependency
  direction and would make `QParamMeaning` unusable by a new lane).  The lanes must not each
  re-derive the bridge.  So the bridge sits ABOVE both and BELOW every consumer, and it is the only
  place the two vocabularies meet.

  ★★ **EVERY NON-TRIVIAL STEP BELOW IS A REUSED LEMMA.**  Nothing here re-proves matrix algebra:

    Mathlib   `Matrix.conjTranspose_list_prod`   `ᴴ` of a product reverses it
              `List.Perm.prod_eq'`               a pairwise-commuting product is permutation-invariant
              `Commute.list_prod_right`          commuting with each factor ⇒ commuting with the product
              `IsIdempotentElem.mul_of_commute`  commuting idempotents multiply to an idempotent
    FormalRV  `pad_u_disjoint_comm'`             DISTINCT-WIRE COMMUTATION (no dim side conditions)
              `BaseComCPTP.proj_conjTranspose`   one-wire Hermiticity
              `BaseUCom.proj_mul_proj`           one-wire idempotence

  ⚠⚠ **A CORRECTION.**  An earlier revision of this file recorded band-projector Hermiticity as an
  OPEN OBLIGATION, on the stated ground that the tree contained "no cross-wire commutation lemma at
  all".  That was wrong — I had grepped only `FormalRV/Core/*.lean` with patterns that missed it.
  `pad_u_disjoint_comm'` has been in `FormalRV/Core/UnitarySem/UnitarySemantics.lean:284` all along,
  and `proj_conjTranspose` is proved in FIVE separate places.  Both are now reused, and the
  obligation is discharged in §4.
-/
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Examples.DJ.GadgetSpec
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.Shor.ProgramAdapters.BaseComCPTP

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Bridge

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework Matrix

/-! ## §1 THE WIRE LIST A `c` BAND NAMES

`c[0,n)` with record base `rec` is wires `[rec, rec+1, …, rec+n-1]` — record-relative in the spec,
absolute on the rail.  Both lanes' `recProj` fold over exactly this list. -/

/-- The wires of `c[0, n)` at record base `rec`. -/
def recWires (rec n : Nat) : List Nat := (List.range n).map (fun j => rec + j)

/-- ★ **THE CORE'S BAND PROJECTOR, ON A RECORD BAND, IS A PLAIN `List.range` FOLD.**
    This is the shape both lanes wrote by hand. -/
theorem bandProj_recWires (dim rec n : Nat) (bitAt : Nat → Bool) :
    bandProj dim (recWires rec n) bitAt
      = (List.range n).foldl (fun M i => M * BaseUCom.proj (rec + i) dim (bitAt i)) 1 := by
  classical
  -- Fold over `List.range' k m`: the element and the `zipIdx` counter stay locked together, so the
  -- pair is `(rec + i, i)` at every step.
  have key : ∀ (m k : Nat) (P : Square dim),
      (((List.range' k m).map (fun j => rec + j)).zipIdx k).foldl
          (fun P p => P * BaseUCom.proj p.1 dim (bitAt p.2)) P
        = (List.range' k m).foldl (fun M i => M * BaseUCom.proj (rec + i) dim (bitAt i)) P := by
    intro m
    induction m with
    | zero => intro k P; rfl
    | succ t ih => intro k P; simpa using ih (k + 1) (P * BaseUCom.proj (rec + k) dim (bitAt k))
  simpa [bandProj, recWires, List.range_eq_range'] using key n 0 1

/-- ★★★★★ **A RECORD BAND SUPPORTS A STATE AS SOON AS EACH OF ITS WIRES DOES.**

⚠ THE `outcomes` COMPANION OF `padBand_stabilises`, ON THE SHAPE THE LANES ACTUALLY HAVE.  A Born
read is `trace (P * ρ)`, so a `Pr[…] = 1` line needs the ONE-SIDED `P * ρ = ρ`; and what a lane
proves is per-wire (`FormalRV.Examples.DJ.Spec.proj_minusAt_eq`, `Grover.ZeroAt`).  Going through `bandProj_recWires`
turns the band into a plain `List.range` fold, so this is an induction on `n` and nothing else —
no `zipIdx`, no `Nodup`, no commutation. -/
theorem range_foldl_proj_support {dim : Nat} (ρ : Square dim) (base : Nat) (bitAt : Nat → Bool) :
    ∀ n : Nat, (∀ i, i < n → BaseUCom.proj (base + i) dim (bitAt i) * ρ = ρ) →
      (List.range n).foldl (fun M i => M * BaseUCom.proj (base + i) dim (bitAt i)) 1 * ρ = ρ
  | 0, _ => by simp
  | (m + 1), h => by
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Matrix.mul_assoc, h m (by omega)]
      exact range_foldl_proj_support ρ base bitAt m (fun i hi => h i (by omega))

/-- ★★★ …stated directly on the band projector a `Pr[…]` reads. -/
theorem bandProj_recWires_support {dim : Nat} (ρ : Square dim) (base n : Nat)
    (bitAt : Nat → Bool)
    (h : ∀ i, i < n → BaseUCom.proj (base + i) dim (bitAt i) * ρ = ρ) :
    bandProj dim (recWires base n) bitAt * ρ = ρ := by
  rw [bandProj_recWires]
  exact range_foldl_proj_support ρ base bitAt n h

/-! ## §2 GROVER — `readsProb` IS `bandReadsProb` -/

/-- ★★★ **THE ALIAS.**  Grover's read-off is the core's, at the record band, LSB-first.
    Not "agrees numerically" — the same object. -/
theorem grover_readsProb_eq (dim rec n s : Nat) (ρ : DensityMat dim) :
    FormalRV.Examples.Grover.Spec.readsProb dim rec n s ρ = bandReadsProb dim (recWires rec n) s ρ := by
  unfold FormalRV.Examples.Grover.Spec.readsProb bandReadsProb FormalRV.Examples.Grover.Spec.recProj
  rw [bandProj_recWires]

/-! ## §3 DJ — THE SAME PROJECTOR, AT `v = 0` -/

/-- The bit pattern of `0` is `false` everywhere — so `bandProj … (Nat.testBit 0)` IS DJ's
    all-zeros `recProj`. -/
theorem djRecProj_eq (dim rec n : Nat) :
    FormalRV.Examples.DJ.Spec.recProj dim rec n = bandProj dim (recWires rec n) (Nat.testBit 0) := by
  rw [bandProj_recWires]
  unfold FormalRV.Examples.DJ.Spec.recProj
  simp only [Nat.zero_testBit]
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.foldl_append, ih]
      simp

/-- ★ DJ's read-off, written entirely in core vocabulary. -/
theorem dj_probAllRecordsZero_eq (dim rec n : Nat) (ρ : DensityMat dim) :
    FormalRV.Examples.DJ.Spec.probAllRecordsZero dim ρ rec n
      = (Matrix.trace (bandProj dim (recWires rec n) (Nat.testBit 0) * ρ
          * (bandProj dim (recWires rec n) (Nat.testBit 0))ᴴ)).re := by
  unfold FormalRV.Examples.DJ.Spec.probAllRecordsZero
  rw [djRecProj_eq]

/-! ## §4 THE BAND PROJECTOR IS A HERMITIAN IDEMPOTENT — **FROM THE CORE, NOT RE-PROVED**

★★ An earlier revision of this file carried its own `prod_conjTranspose`, `prod_idem`,
`bandFactors`, `bandFactors_pairwise` and a bespoke `trace_sandwich_eq`.  All of that has moved
into `FormalRV/QParamSpec/QParamMeaning.lean` §1c and been generalised from `bandProj` to `padBand`, so
it now serves EVERY `Writer` flavour — `|0⟩`/`|e⟩` bands and `|+⟩`/`|−⟩` bands alike — instead of
only the computational-basis one.  A bridge should ALIAS, not own theory. -/

/-- The record band never repeats a wire. -/
theorem recWires_nodup (rec n : Nat) : (recWires rec n).Nodup :=
  List.Nodup.map (fun _ _ hab => by omega) List.nodup_range

/-! ## §5 THE TWO TRACE FORMULAS COINCIDE -/

/-- ★★★★ **THE DJ ALIAS, COMPLETE.**  DJ's `Pr[all records = 0]` IS the core's `Pr[c[0,n) = 0]` —
    same projector, same number, no residual. -/
theorem dj_probAllRecordsZero_is_bandReadsProb (dim rec n : Nat) (ρ : DensityMat dim) :
    FormalRV.Examples.DJ.Spec.probAllRecordsZero dim ρ rec n
      = (bandReadsProb dim (recWires rec n) 0 ρ).re := by
  rw [dj_probAllRecordsZero_eq]
  unfold bandReadsProb
  rw [bandProj_eq_padBand]
  rw [padBand_trace_sandwich dim _ (recWires_nodup rec n) _
        (fun j => FormalRV.Framework.BaseUCom.bool_to_matrix_conjTranspose _) (fun j => bool_to_matrix_idem _)]

/-! ## §6 THE `|−⟩` PRIMITIVE — ONE DEFINITION, NOT TWO

`|+⟩`/`|−⟩` are §6 PRIMITIVE WRITERS of the grammar, so the core owns them.  DJ owned one first.
The core now uses DJ's spelling verbatim, so the alias is `rfl` and DJ's verified calculus
(`minusProj_eq_pad`, `pad_comm_minusProj`, `cnot_minusProj`, …) applies to the core's `pmProj`
without a single further lemma. -/

/-- ★★★ **THE ALIAS — AND IT IS `rfl`.** -/
theorem minusProj_is_pmProj (dim q : Nat) :
    FormalRV.Examples.DJ.Spec.minusProj q dim = pmProj dim q true := rfl

/-- ★★ **THE 2×2 CELLS AGREE TOO** — the core's `pmMat true` IS the matrix DJ's
    `minusProj_eq_pad` names.  With `minusProj_is_pmProj` above, that pins BOTH levels: the
    operator and the cell it pads. -/
theorem pmMat_true_is_djs_cell :
    pmMat true = rotation (Real.pi / 2) 0 Real.pi
      * BaseUCom.bool_to_matrix true * rotation (Real.pi / 2) 0 Real.pi := rfl

/-- ★ …and therefore DJ's own `minusProj_eq_pad` and the core's general `pmProj_eq_pad` are the
    same statement.  Stated as a CONSUMER of DJ's lemma so that, if the two ever drift apart, this
    line goes red rather than the duplication going unnoticed. -/
theorem dj_minusProj_eq_pad_is_the_core_lemma (dim q : Nat) :
    FormalRV.Examples.DJ.Spec.minusProj q dim = pad_u dim q (pmMat true) :=
  FormalRV.Examples.DJ.Spec.minusProj_eq_pad dim q

/-! ⚠ `FormalRV/QParamSpec/DJ.lean`'s `pad_comm_minusProj` needs NO alias: it is now literally the
`minus := true` instance of the core's `pad_comm_pmProj`, because `minusProj` and `pmProj … true`
are the same term by `rfl`.  Restating it here would re-introduce the duplication this file exists
to remove. -/

end FormalRV.QParamSpec.QParamSpec.Bridge
