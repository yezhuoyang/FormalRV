/-
  FormalRV.QEC.Semantics.IsotropyReduction
  ────────────────────────────────────────
  **★★★★★ THE SYMPLECTIC ISOTROPY CLAUSE, REDUCED TO THE CSS CONDITION.**

  ## ⚠ THE REDUNDANCY THIS REMOVES

  `SympGadget.verify` checks `isotropic m S`, a scan over **every ordered pair** of generators:

  ```
      isotropic m S = S.all (fun p => S.all (fun q => ! sympBit m p q))
  ```

  For a CSS-shaped generator set — `ofCSS n hx hz`, i.e. X-rows `(r|0)` and Z-rows `(0|r)`, which is
  every code in this development and essentially every code in the literature — most of that work is
  provably wasted.  The `X`/`X` pairs and the `Z`/`Z` pairs are orthogonal **by construction**: an
  X-row has empty Z-sector, so the symplectic form cannot see it.  Only the `|hx| · |hz|` cross pairs
  carry content, and they are exactly the classical CSS condition `H_X H_Zᵀ = 0`.

  §3 proves the equivalence, so the quadratic symplectic scan may be replaced by the check the code
  already carries:

  ```
      isotropic n (ofCSS n hx hz)  =  orthogonal hx hz
  ```

  ## ★ WHY THIS IS ELEGANCE AND NOT MICRO-OPTIMISATION

  Three things follow, and each removes a piece of design rather than a few cycles.

  * **`dataIsotropicOK` is redundant for any gadget whose data code is CSS.**  It re-derives
    `css_condition`, which the code satisfies by construction and already proves (§4).
  * The symplectic carrier stops being a *separate* commutation theory.  On CSS input it IS the
    classical one, so there is one notion of commutation in the development, not two.
  * The `RectAt` hypothesis is needed on `hx` **only**.  The Z-rows need no shape hypothesis at all,
    which the first draft of this file did not notice — see the note on `isotropic_ofCSS`.

  ## WHAT IS NOT CLAIMED

  This says nothing about a *merged* code whose rows are genuinely mixed-type (`lpMixed`,
  `lpCross2`).  There the full symplectic scan is doing real work and must stay.  The reduction is
  exactly as general as CSS-shaped input, which is a hypothesis, not an assumption.

  No `sorry`, no `axiom`, no `native_decide`, no proof by enumeration.
-/
import FormalRV.QEC.Semantics.SympGadgetVerifier
import FormalRV.QEC.GF2Witness
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.IsoRed

open FormalRV.Framework.LDPC
open FormalRV.QEC.Semantics.Symp
open FormalRV.QEC.Codes.LP.Basis (lp15 lp15_css)
open FormalRV.QEC (CSSCode)

/-! ## §1. ★★ THE ZERO SECTOR ANNIHILATES THE FORM. -/

theorem dotBit_zero_right (v : BoolVec) (n : Nat) : dotBit v (zero_vec n) = false := by
  show decide (((v.zip (List.replicate n false)).countP (fun p => p.1 && p.2)) % 2 = 1) = false
  have hz : (v.zip (List.replicate n false)).countP (fun p => p.1 && p.2) = 0 := by
    refine List.countP_eq_zero.mpr ?_
    intro x hx
    have : x.2 = false := by
      have := (List.of_mem_zip hx).2
      simpa using List.eq_of_mem_replicate this
    simp [this]
  simp [hz]

theorem dotBit_zero_left (v : BoolVec) (n : Nat) : dotBit (zero_vec n) v = false := by
  rw [dotBit_comm]; exact dotBit_zero_right v n

/-! ## §2. ★★ THE SECTORS OF A CSS-EMBEDDED ROW. -/

theorem xs_xType (n : Nat) (v : BoolVec) (h : v.length = n) : xs n (xType n v) = v :=
  List.take_left' h

theorem zs_xType (n : Nat) (v : BoolVec) (h : v.length = n) : zs n (xType n v) = zero_vec n :=
  List.drop_left' h

theorem xs_zType (n : Nat) (v : BoolVec) : xs n (zType n v) = zero_vec n :=
  List.take_left' (by simp [zero_vec])

theorem zs_zType (n : Nat) (v : BoolVec) : zs n (zType n v) = v :=
  List.drop_left' (by simp [zero_vec])

/-- **★★ SAME-SECTOR PAIRS COMMUTE, ALWAYS.**  This is the half of the quadratic scan that carries
no information. -/
theorem sympBit_xType_xType (n : Nat) (v w : BoolVec) (hv : v.length = n) (hw : w.length = n) :
    sympBit n (xType n v) (xType n w) = false := by
  show (dotBit (xs n (xType n v)) (zs n (xType n w))
        != dotBit (zs n (xType n v)) (xs n (xType n w))) = false
  rw [xs_xType n v hv, zs_xType n w hw, zs_xType n v hv, xs_xType n w hw,
      dotBit_zero_right, dotBit_zero_left]
  rfl

theorem sympBit_zType_zType (n : Nat) (v w : BoolVec) :
    sympBit n (zType n v) (zType n w) = false := by
  show (dotBit (xs n (zType n v)) (zs n (zType n w))
        != dotBit (zs n (zType n v)) (xs n (zType n w))) = false
  rw [xs_zType, zs_zType, zs_zType, xs_zType, dotBit_zero_left, dotBit_zero_right]
  rfl

/-- **★★ AND A CROSS PAIR IS EXACTLY THE GF(2) INNER PRODUCT.**  This is the half that does. -/
theorem sympBit_xType_zType (n : Nat) (v w : BoolVec) (hv : v.length = n) :
    sympBit n (xType n v) (zType n w) = dotBit v w := by
  show (dotBit (xs n (xType n v)) (zs n (zType n w))
        != dotBit (zs n (xType n v)) (xs n (zType n w))) = _
  rw [xs_xType n v hv, zs_zType, zs_xType n v hv, xs_zType, dotBit_zero_left]
  cases dotBit v w <;> rfl

theorem sympBit_zType_xType (n : Nat) (v w : BoolVec) (hw : w.length = n) :
    sympBit n (zType n v) (xType n w) = dotBit v w := by
  show (dotBit (xs n (zType n v)) (zs n (xType n w))
        != dotBit (zs n (zType n v)) (xs n (xType n w))) = _
  rw [xs_zType, zs_xType n w hw, zs_zType, xs_xType n w hw, dotBit_zero_left]
  cases dotBit v w <;> rfl

/-! ## §3. ★★★★★ THE REDUCTION. -/

theorem isotropic_iff (n : Nat) (S : BoolMat) :
    isotropic n S = true ↔ ∀ p ∈ S, ∀ q ∈ S, sympBit n p q = false := by
  simp [isotropic, List.all_eq_true]

/-- **★★★★★ THE SYMPLECTIC SCAN ON CSS INPUT IS THE CSS CONDITION.**

Note the hypothesis: only the **X-rows** need to be rectangular.  The Z-rows need no shape
condition, because every pair they take part in either vanishes structurally or is read through the
X-row's sectors.  A draft of this file carried a `RectAt n hz` hypothesis; Lean's unused-variable
warning is what removed it. -/
theorem isotropic_ofCSS (n : Nat) (hx hz : BoolMat) (hxr : RectAt n hx) :
    isotropic n (ofCSS n hx hz) = orthogonal hx hz := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [isotropic_iff, orthogonal_iff]
  constructor
  · intro h ra hra rb hrb
    have hp : xType n ra ∈ ofCSS n hx hz :=
      List.mem_append_left _ (List.mem_map_of_mem hra)
    have hq : zType n rb ∈ ofCSS n hx hz :=
      List.mem_append_right _ (List.mem_map_of_mem hrb)
    have hh := h _ hp _ hq
    rwa [sympBit_xType_zType n ra rb (hxr ra hra)] at hh
  · intro h p hp q hq
    rcases List.mem_append.mp hp with h1 | h1 <;> rcases List.mem_append.mp hq with h2 | h2
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
      exact sympBit_xType_xType n a b (hxr a ha) (hxr b hb)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
      show sympBit n (xType n a) (zType n b) = false
      rw [sympBit_xType_zType n a b (hxr a ha)]
      exact h a ha b hb
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
      show sympBit n (zType n a) (xType n b) = false
      rw [sympBit_zType_xType n a b (hxr b hb), dotBit_comm]
      exact h b hb a ha
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
      exact sympBit_zType_zType n a b

/-! ## §4. ★★★ THE CLAUSE THAT BECOMES REDUNDANT. -/

/-- `lp15S` is literally the CSS embedding of the constructed code's check matrices. -/
theorem lp15S_eq_ofCSS : lp15S = ofCSS 15 lp15.hx lp15.hz := rfl

/-- **★★★★★ `dataIsotropicOK` IS THE CODE'S OWN CSS CONDITION.**  For a gadget whose data
stabilizers are the CSS embedding of a code, the clause re-derives `orthogonal hx hz` — which the
code satisfies by construction and which is checked once, when the code is built.

So the clause carries no independent content on CSS input, and the pipeline may drop it there. -/
theorem dataIsotropic_is_css_condition (hxr : RectAt 15 lp15.hx) :
    isotropic 15 lp15S = orthogonal lp15.hx lp15.hz := by
  rw [lp15S_eq_ofCSS]
  exact isotropic_ofCSS 15 lp15.hx lp15.hz hxr

/-! ### §4b. ★★★★★ THE CLAUSE, DISCHARGED FOR EVERY CSS CODE AT EVERY WIDTH.

The point of §4 is not that `lp15` is convenient.  `matrix_has_n_cols` IS `rectAtB`, and
`css_condition` IS `orthogonal`, so a code's OWN structural theorems discharge the gadget clause —
∀ code, ∀ width, with no per-gadget computation. -/

/-- `matrix_has_n_cols` and `rectAtB` are the same predicate, spelled twice. -/
theorem rect_of_hasCols {mat : BoolMat} {n : Nat}
    (h : matrix_has_n_cols mat n = true) : RectAt n mat := rectAtB_sound h

/-- **★★★★★ FOR ANY WELL-SHAPED CSS CODE, THE SYMPLECTIC ISOTROPY CLAUSE *IS* `css_condition`.** -/
theorem isotropic_ofCSS_of_code (c : CSSCode) (hw : c.well_shaped = true) :
    isotropic c.n (ofCSS c.n c.hx c.hz) = c.css_condition :=
  isotropic_ofCSS c.n c.hx c.hz (rect_of_hasCols ((Bool.and_eq_true _ _).mp hw).1)

/-- **★★★ SO `dataIsotropicOK` COSTS NOTHING.**  A code that has been validated once — as every code
in this development is, at construction — discharges the gadget clause for free. -/
theorem dataIsotropic_free (c : CSSCode) (hw : c.well_shaped = true) (hc : c.css_condition = true) :
    isotropic c.n (ofCSS c.n c.hx c.hz) = true := by
  rw [isotropic_ofCSS_of_code c hw]; exact hc

/-- **★★★★★ THE `lp15` INSTANCE, DISCHARGED FROM THE CODE'S OWN THEOREM.**  `lp15_css` already
exists and is gated; this reuses it instead of re-deciding the quadratic scan. -/
theorem lp15_dataIsotropic_free : isotropic 15 lp15S = true := by
  rw [lp15S_eq_ofCSS]
  exact dataIsotropic_free lp15 (by decide) lp15_css

/-! ## §5. ★★ NON-VACUITY.

Both sides are computed, so the equivalence is not between two things that are trivially `true`:
`orthogonal` on a NON-orthogonal pair is `false`, and the reduction transports that. -/

theorem lp15_hx_rect : RectAt 15 lp15.hx := rectAtB_sound (by decide)

/-- The real instance: `lp15`'s data stabilizers are isotropic, and equivalently its check matrices
are orthogonal. -/
theorem lp15_isotropic_eq_orthogonal :
    isotropic 15 lp15S = orthogonal lp15.hx lp15.hz :=
  dataIsotropic_is_css_condition lp15_hx_rect

/-- **⚠★★ AND THE REDUCTION IS NOT VACUOUS ON THE `false` SIDE.**  Perturbing one X-check so that it
overlaps a Z-check in a single position breaks BOTH sides together — so the equivalence transports
failure, not merely success. -/
def badHx : BoolMat := [ind 15 [0]]

theorem bad_not_orthogonal : orthogonal badHx lp15.hz = false := by decide

theorem bad_not_isotropic : isotropic 15 (ofCSS 15 badHx lp15.hz) = false := by
  rw [isotropic_ofCSS 15 badHx lp15.hz (rectAtB_sound (by decide))]
  exact bad_not_orthogonal

/-! ## §6. THE GATE. -/

#verify_clean dotBit_zero_right
#verify_clean dotBit_zero_left
#verify_clean xs_xType
#verify_clean zs_xType
#verify_clean xs_zType
#verify_clean zs_zType
#verify_clean sympBit_xType_xType
#verify_clean sympBit_zType_zType
#verify_clean sympBit_xType_zType
#verify_clean sympBit_zType_xType
#verify_clean isotropic_iff
#verify_clean isotropic_ofCSS
#verify_clean lp15S_eq_ofCSS
#verify_clean rect_of_hasCols
#verify_clean isotropic_ofCSS_of_code
#verify_clean dataIsotropic_free
#verify_clean lp15_dataIsotropic_free
#verify_clean dataIsotropic_is_css_condition
#verify_clean lp15_hx_rect
#verify_clean lp15_isotropic_eq_orthogonal
#verify_clean bad_not_orthogonal
#verify_clean bad_not_isotropic

end FormalRV.QEC.Semantics.IsoRed
