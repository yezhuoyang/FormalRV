/-
  FormalRV/QEC/Codes/LiftedProduct/LPSurgeryAncilla.lean — AN ANCILLA SYSTEM FOR MEASURING AN
  ARBITRARY LOGICAL PAULI.  Correct for every CSS code and every operator; deliberately NOT optimal.

  ## The question this answers

  `ParallelToffoliGeneric` §4 stopped at: measuring an arbitrary logical `P̄` needs an ancilla system
  built for that operator, and the paper prices the worst case at `O(exp(k_p))` distinct systems
  (main.tex:448).  That is a statement about how many DISTINCT gadgets a fixed-connectivity machine
  must pre-build.  It is NOT a statement that constructing one is hard.  This module constructs one,
  for any target, with no search.

  ## The construction (chain + prefix-sum deformation)

  Target: an X-type logical `v`, support `S = {q₁ < … < q_w}`.

    ancillas      a₁ … a_{w-1}, one per gap;
    new X-checks  C₁ = X̄_{q₁} X̄_{a₁},  C_i = X̄_{a_{i-1}} X̄_{q_i} X̄_{a_i},  C_w = X̄_{a_{w-1}} X̄_{q_w}.

  Their product is `X̄_v` on the data and identity on the ancillas — every `a_j` occurs in exactly two
  checks — so the merged stabilizer group CONTAINS the target, which is what makes measuring the
  `C_i` determine it.  Each `C_i` has weight ≤ 3, so the X side stays LDPC.

  Individually the `C_i` do NOT commute with the code's Z-checks: `C_i` meets a Z-check `h` in one
  data qubit whenever `q_i ∈ supp h`.  The repair is forced and unique: extend `h` onto the ancillas
  by the PREFIX SUMS of its overlap pattern.  Writing `hits_i = [q_i ∈ supp h]` and
  `x_j = hits₁ ⊕ … ⊕ hits_j`, the overlap of `C_i` with the extended check is

      hits_i ⊕ x_{i-1} ⊕ x_i     (with x₀ = 0),

  which is `false` IDENTICALLY — `xAt_succ` / `chain_overlap_even` below, no hypothesis at all.
  The construction's single side condition appears exactly once, at the LAST check, where the
  ancilla `a_w` does not exist and the missing term is `x_w`.  That term is
  `hits₁ ⊕ … ⊕ hits_w = |supp v ∩ supp h| mod 2`, i.e. zero precisely because `v ∈ ker H_Z`.

  **So the ancilla system's one consistency condition is the CSS condition on the operator being
  measured.**  That is `last_overlap_even`.

**And that argument is now WIRED INTO §3's `CSSCode`.**  `mergeForLogical_css` (§3b) proves

      c.well_shaped → c.css_condition → (∀ h ∈ c.hz, target commutes with h)
        → (mergeForLogical c S).css_condition = true

  for EVERY code and EVERY target, with no `decide` and no hypothesis on `S` beyond commutation --
  `S` need not even be sorted, and the empty target is allowed.  `par_ancRow_prefRow` is where
  `last_overlap_even` is consumed, in exactly one branch (`i = w - 1`).

  ## What is proved, forall code and forall target

  * `mergeForLogical_css` — the merged object IS a CSS code, given only that the target commutes
    with the opposite sector.  No `decide`, no hypothesis on `S` (not even sortedness).
  * `mergeForLogicalZ_css` — the Z sector, by duality (`swapSectors`).  No new mathematics.
  * `mergeProgram_css` — an ARBITRARY-LENGTH SEQUENCE of X- and Z-type logical measurements
    compiles to a CSS code.  Composition is immediate precisely because the theorem binds the CODE:
    the deformed code is a legitimate input to the next measurement.
  * `mergeProgram_extraction_measures` — and the whole program's syndrome-extraction circuit
    measures that code's stabilizers.
  * `ancRows_cancel` — every ancilla column of the chain-row product is zero, so the product is
    supported on the data: the target, not the target tensored with ancilla junk.

  Non-vacuity: `twoStep_compiles` discharges `ProgramOK` at a real code for `X̄0` then `Z̄1`, and
  `anticommuting_second_measurement_is_refused` shows the side condition REFUSES `X̄0` then `Z̄0` —
  the composition hypothesis is the physics, not bookkeeping.

  ## ⚠ INSTANTIATING AT `lpproc` — AND WHY IT IS NOT DONE BY `decide`

  Applying this to the real `[[1122, 148]]` processor block needs ONE fact about ONE operator:
  `StepOK lpproc (.xMeas S)`, i.e. the target commutes with all 495 Z-checks.  A brute-force kernel
  `decide` DOES discharge it — measured at ≈ 5m40s, plus ≈ 5 min more for the genuineness witness.
  That was built, measured, and then REMOVED: an 11-minute enumeration per logical operator is not
  a compiler, and any GF(2)-level statement about `lpproc.hz` pays ≥ 555,390 Bool-cell constructions
  just to materialise the matrix from `liftMat`.

  The mathematics makes it unnecessary.  The weight-22 target found by
  `.recycle_design/validate_lpproc_ppm_surgery.py` has support = ring columns 8 and 9, offsets
  `{0, 3, …, 30}` in each 33-block — it is the lift of the RING vector carrying the NORM ELEMENT

      N = 1 + x³ + x⁶ + ⋯ + x³⁰   in   R = F₂[x]/(x³³ + 1),      x³ · N = N.

  A monomial entry `x^e` in column `c` meets that block in one place iff `3 ∣ (r + e)`, so a lifted
  Z-row meets the target in `[3 ∣ (r+e₈)] + [3 ∣ (r+e₉)]` places — EVEN for every lift index `r`
  exactly when `e₈ ≡ e₉ (mod 3)`.  Only 3 of the 15 ring rows touch columns 8/9, with exponent
  pairs `(0,0)`, `(11,26)`, `(15,21)`.  All three agree mod 3.

  **So `H_Z · target = 0` — a 495 × 1122 GF(2) statement — is decided by a 15 × 2 table of
  exponents, and the argument is independent of the lift size.**  Verified in
  `.recycle_design/validate_lp_surgery_ancilla.py` §5, against the GF(2) truth.

  ⚠ The LEAN bridge for that is NOT written.  It needs four lemmas, none exotic:
    1. `liftrow_getD` — index a lifted row at `c·ℓ + s` (adapt `LPCssCondition.liftMat_entry`);
    2. the monomial case, from `circulant_mono_row` (already here);
    3. the per-column collapse: `xor` over `s ∈ {0, d, 2d, …}` of `decide (s = k)` is `decide (d ∣ k)`;
    4. assembly, with `d ∣ ℓ`.
  Until those exist, the `lpproc` instantiation is a PYTHON result, not a Lean one.  Said plainly
  rather than shipped as an 11-minute `decide`.

  ## ⚠ What this is NOT

  * NOT fault-tolerant.  A valid CSS code is not a gadget.  Distance is not established here for the
    merged code, and `SYSTEM_MODEL_ASSUMPTIONS`-style `τ_s = Θ(d)` is untouched.
  * NOT bounded-degree.  The X side is weight ≤ 3, but extending a Z-check by a prefix sum adds up
    to `w-1` qubits, so the merged Z-checks are UNBOUNDED.  Ext. Data Table 3's `lpproc` gadget has
    degree 10; this one does not, and that is the whole gap.  Measured at `lpproc` in
    `.recycle_design/validate_lp_surgery_ancilla.py`: a weight-66 target takes the Z-check weight
    from 8 to 70.
  * NOT smaller in any meaningful sense.  At the paper's `|P̄| = 69` target (physical weight 460)
    this asks for 459 ancillas against the paper's 813 — but the 813 buys bounded degree and a
    distance estimate, and fewer qubits is not better when the missing property is fault tolerance.

  The numerical companion verifies the assembled merged code on REAL `lpproc` logical operators in
  both sectors, and confirms the kernel hypothesis is load-bearing: perturbed targets that leave
  `ker H_Z` are refused 24/24.
-/
import FormalRV.QEC.Codes.LiftedProduct.LPRingCss
import FormalRV.QEC.Codes.LiftedProduct.LPLogicalBasis
import FormalRV.QEC.Circuit.SyndromeExtraction
import FormalRV.QEC.Circuit.CircuitSemantics
import FormalRV.QEC.Circuit.ExtractionCount
import FormalRV.Verifier.ProofGate

set_option maxRecDepth 8000

namespace FormalRV.QEC.Surgery

open FormalRV.Framework.LDPC
open FormalRV.QEC.Algebraic
open FormalRV.QEC.Circuit
open FormalRV.Resource

/-! ## §1. Prefix parities. -/

/-- XOR of a Bool list. -/
def xorAll (l : List Bool) : Bool := l.foldl xor false

/-- `xAt hits j` = `hits₁ ⊕ … ⊕ hits_j`, the ancilla `a_j`'s share of the deformation.
`xAt hits 0 = false`: there is no ancilla `a₀`. -/
def xAt (hits : List Bool) (j : Nat) : Bool := xorAll (hits.take j)

@[simp] theorem xAt_zero (hits : List Bool) : xAt hits 0 = false := rfl

theorem xorAll_append_one (l : List Bool) (b : Bool) : xorAll (l ++ [b]) = xor (xorAll l) b := by
  unfold xorAll
  rw [List.foldl_append]
  rfl

/-- **The recurrence.**  Each ancilla's share differs from the previous one by exactly the hit at
that position — which is what makes the chain telescope. -/
theorem xAt_succ (hits : List Bool) (i : Nat) (hi : i < hits.length) :
    xAt hits (i + 1) = xor (xAt hits i) (hits.getD i false) := by
  unfold xAt
  have h1 : hits.take (i + 1) = hits.take i ++ [hits.getD i false] := by
    rw [List.take_add_one]
    congr 1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [h1, xorAll_append_one]

/-- **★★★★★★ EVERY INTERIOR CHAIN CHECK COMMUTES — WITH NO HYPOTHESIS AT ALL.**

The overlap of `C_i` with a prefix-sum-extended Z-check is `hits_i ⊕ x_{i-1} ⊕ x_i`, and that is
identically `false`.  The deformation is not a repair that happens to work; it is forced. -/
theorem chain_overlap_even (hits : List Bool) (i : Nat) (hi : i < hits.length) :
    xor (xor (hits.getD i false) (xAt hits i)) (xAt hits (i + 1)) = false := by
  rw [xAt_succ hits i hi]
  cases hits.getD i false <;> cases xAt hits i <;> rfl

/-- `xAt` at the full length is the total parity. -/
theorem xAt_length (hits : List Bool) : xAt hits hits.length = xorAll hits := by
  unfold xAt; rw [List.take_length]

/-- **★★★★★★ AND THE LAST CHECK COMMUTES EXACTLY WHEN THE TARGET DOES.**

`C_w` has no `a_w`, so its overlap is `hits_w ⊕ x_{w-1}` — missing the `x_w` term that made the
interior cases cancel.  `xorAll hits = false` IS `|supp v ∩ supp h|` even, i.e. `v ∈ ker H_Z`.  So
the ancilla system's one consistency condition is the CSS condition on the operator, and it is used
exactly here and nowhere else. -/
theorem last_overlap_even (hits : List Bool) (hne : hits ≠ []) (h : xorAll hits = false) :
    xor (hits.getD (hits.length - 1) false) (xAt hits (hits.length - 1)) = false := by
  have hpos : 0 < hits.length := List.length_pos_of_ne_nil hne
  have hlt : hits.length - 1 < hits.length := by omega
  have key := chain_overlap_even hits (hits.length - 1) hlt
  rw [show hits.length - 1 + 1 = hits.length from by omega, xAt_length, h] at key
  simpa using key

/-- **THE HYPOTHESIS IS LOAD-BEARING.**  With an ODD total parity the last check anticommutes — so
`last_overlap_even` is not true for a trivial reason, and a target outside `ker H_Z` really is
refused.  This is the Lean counterpart of the numerical control that rejects 24/24 perturbed
targets. -/
theorem last_overlap_odd_when_target_does_not_commute :
    xorAll [true] = true
    ∧ xor (([true] : List Bool).getD 0 false) (xAt [true] 0) = true := by decide

/-! ## §2. The ancilla incidence, and why the product is the target. -/

/-- Ancilla `a_j` (0-indexed) belongs to chain checks `C_j` and `C_{j+1}` — and to no others. -/
def ancIn (i j : Nat) : Bool := decide (j + 1 = i) || decide (j = i)

/-- **THE INCIDENCE COUNT, IN CLOSED FORM.**  Ancilla `a_j` occurs in `C_j` and in `C_{j+1}`, so
its multiplicity in a chain of `w` checks is just how many of those two indices exist. -/
theorem count_ancIn (w j : Nat) :
    ((List.range w).map (ancIn · j)).count true
      = (if j < w then 1 else 0) + (if j + 1 < w then 1 else 0) := by
  induction w with
  | zero => simp [ancIn]
  | succ p ih =>
      rw [List.range_succ, List.map_append, List.count_append, ih]
      simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil, ancIn]
      by_cases h1 : j + 1 = p <;> by_cases h2 : j = p <;>
        simp [h1, h2] <;> split_ifs <;> omega

/-- **★★★★★ EVERY INTERIOR ANCILLA OCCURS IN EXACTLY TWO CHAIN CHECKS**, hence cancels from the
product: the product of all `C_i` is the target on the data and the IDENTITY on the ancillas.
Without this the merged group would not contain `X̄_v` and measuring the `C_i` would determine
nothing. -/
theorem ancilla_occurs_twice (w j : Nat) (hj : j + 1 < w) :
    ((List.range w).map (ancIn · j)).count true = 2 := by
  rw [count_ancIn]
  simp [show j < w from by omega, hj]

/-- ⚠ AND THE INDEX PAST THE LAST GAP DOES NOT — it occurs once.  That is exactly why the chain
carries `w-1` ancillas and not `w`, so the count is attributable rather than chosen. -/
theorem ancilla_at_the_end_occurs_once (w : Nat) (hw : 0 < w) :
    ((List.range w).map (ancIn · (w - 1))).count true = 1 := by
  rw [count_ancIn]
  simp [show w - 1 < w from by omega, show ¬(w - 1 + 1 < w) from by omega]

/-! ## §3. Concrete instances of the parity core. -/

/-- The interior identity, exhibited on a real overlap pattern with two hits — the LDPC case, where
a weight-8 Z-check meets a logical support twice. -/
theorem two_hit_pattern :
    xorAll [false, true, false, false, true, false] = false
    ∧ (List.range 6).all (fun i =>
        xor (xor (([false, true, false, false, true, false] : List Bool).getD i false)
                 (xAt [false, true, false, false, true, false] i))
            (xAt [false, true, false, false, true, false] (i + 1)) == false) = true := by decide

/-- The prefix sums of that pattern: the ancillas the extension actually touches form the INTERVAL
between the two hits.  This is where the merged Z-check weight comes from, and why it is not
bounded — the interval can be as long as the support. -/
theorem two_hit_prefix_is_an_interval :
    (List.range 5).map (xAt [false, true, false, false, true, false])
      = [false, false, true, true, true] := by decide


/-! ## §3. THE MERGED CODE, AS AN ACTUAL `CSSCode`. -/

/-- Indicator row of length `n` with a single `true` at index `i`.  Recursive, so inductions over
it are natural. -/
def indic : Nat -> Nat → BoolVec
  | 0,     _     => []
  | n + 1, 0     => true :: List.replicate n false
  | n + 1, i + 1 => false :: indic n i

theorem indic_length : ∀ (n i : Nat), (indic n i).length = n
  | 0,     _     => rfl
  | _ + 1, 0     => by simp [indic]
  | n + 1, i + 1 => by simp [indic, indic_length n i]

/-- Ancilla incidence row of the chain check `C_i`: length `a`, true exactly at `i-1` and `i`. -/
def ancRow (a i : Nat) : BoolVec := (List.range a).map (ancIn i)

@[simp] theorem ancRow_length (a i : Nat) : (ancRow a i).length = a := by simp [ancRow]

/-- The chain check `C_i` as a full row over data ++ ancillas. -/
def chainRow (n a i q : Nat) : BoolVec := indic n q ++ ancRow a i

@[simp] theorem chainRow_length (n a i q : Nat) : (chainRow n a i q).length = n + a := by
  simp [chainRow, indic_length]

/-- The overlap pattern of a Z-check with the target's support. -/
def hitsOf (S : List Nat) (h : BoolVec) : List Bool := S.map (fun q => h.getD q false)

/-- The prefix-sum ancilla extension of a Z-check: ancilla `a_j` carries `x_{j+1}`. -/
def prefRow (a : Nat) (hits : List Bool) : BoolVec :=
  (List.range a).map (fun j => xAt hits (j + 1))

@[simp] theorem prefRow_length (a : Nat) (hits : List Bool) : (prefRow a hits).length = a := by
  simp [prefRow]

/-- Pad a data row with `a` ancilla zeros - the old X-checks are untouched on the ancillas. -/
def padF (a : Nat) (v : BoolVec) : BoolVec := v ++ List.replicate a false

@[simp] theorem padF_length (a : Nat) (v : BoolVec) : (padF a v).length = v.length + a := by
  simp [padF]

/-- **THE MERGED CODE THAT MEASURES THE X-LOGICAL ON SUPPORT `S`.**

An honest `CSSCode`: `|S| - 1` ancilla qubits, the code's own X-checks padded, the `|S|` chain
checks appended, and every Z-check extended by its prefix sums.  This is the COMPILED ancilla
system, not a description of one. -/
def mergeForLogical (c : CSSCode) (S : List Nat) : CSSCode :=
  { n  := c.n + (S.length - 1)
    hx := c.hx.map (padF (S.length - 1))
            ++ (List.range S.length).map
                 (fun i => chainRow c.n (S.length - 1) i (S.getD i 0))
    hz := c.hz.map (fun h => h ++ prefRow (S.length - 1) (hitsOf S h)) }

/-- The shape in closed form: `|S|-1` new qubits, `|S|` new X-checks, no new Z-checks. -/
theorem mergeForLogical_shape (c : CSSCode) (S : List Nat) :
    (mergeForLogical c S).n = c.n + (S.length - 1)
    ∧ (mergeForLogical c S).hx.length = c.hx.length + S.length
    ∧ (mergeForLogical c S).hz.length = c.hz.length := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [mergeForLogical]

/-- **THE MERGED CODE IS WELL-SHAPED AT EVERY CODE AND EVERY TARGET.**  This is the ONLY hypothesis
the syndrome-extraction correctness theorem needs, which is why §4 is forall-parameter. -/
theorem mergeForLogical_well_shaped (c : CSSCode) (S : List Nat) (hc : c.well_shaped = true) :
    (mergeForLogical c S).well_shaped = true := by
  rw [CSSCode.well_shaped, Bool.and_eq_true, matrix_has_n_cols, matrix_has_n_cols,
      List.all_eq_true, List.all_eq_true] at hc
  obtain ⟨hxr, hzr⟩ := hc
  rw [CSSCode.well_shaped, Bool.and_eq_true, matrix_has_n_cols, matrix_has_n_cols,
      List.all_eq_true, List.all_eq_true]
  constructor
  · intro row hrow
    simp only [mergeForLogical, List.mem_append, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨r, hr, rfl⟩ | ⟨i, _, rfl⟩
    · have hr2 := hxr r hr
      rw [decide_eq_true_eq] at hr2 ⊢
      rw [padF_length, hr2]; rfl
    · rw [decide_eq_true_eq, chainRow_length]; rfl
  · intro row hrow
    simp only [mergeForLogical, List.mem_map] at hrow
    obtain ⟨h, hh, rfl⟩ := hrow
    have hh2 := hzr h hh
    rw [decide_eq_true_eq] at hh2 ⊢
    rw [List.length_append, prefRow_length, hh2]; rfl

/-! ## §3b. THE PARITY CORE, WIRED INTO THE `CSSCode`.

§1 proves the deformation cancels; §3 builds the object.  This section joins them.  The
primitives are a cons-friendly GF(2) inner product (`par`) and its agreement with the
repo's `dotBit`, which lets every merged dot product split at the data/ancilla boundary. -/

/-- GF(2) inner product, defined so that `cons` is definitional. -/
def par : BoolVec → BoolVec → Bool
  | [],      _       => false
  | _ :: _,  []      => false
  | a :: as, b :: bs => xor (a && b) (par as bs)

private theorem decide_succ_mod_two (m : Nat) :
    decide ((m + 1) % 2 = 1) = !decide (m % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h1 : (m + 1) % 2 = 1 := by omega
    simp [h1, h]
  · have h0 : (m + 1) % 2 = 0 := by omega
    simp [h0, h]

theorem dotBit_eq_par : ∀ (u v : BoolVec), dotBit u v = par u v
  | [],      v       => by simp [dotBit, par]
  | _ :: _,  []      => by simp [dotBit, par]
  | a :: as, b :: bs => by
      rw [par, ← dotBit_eq_par as bs]
      unfold dotBit
      rw [List.zip_cons_cons, List.countP_cons]
      by_cases hab : (a && b) = true
      · simp only [hab, if_pos, Bool.true_xor]
        exact decide_succ_mod_two _
      · simp only [Bool.not_eq_true] at hab
        simp [hab]

theorem par_append (a c : BoolVec) (h : a.length = c.length) (b d : BoolVec) :
    par (a ++ b) (c ++ d) = xor (par a c) (par b d) := by
  induction a generalizing c with
  | nil => cases c with
    | nil => simp [par]
    | cons _ _ => simp at h
  | cons x xs ih => cases c with
    | nil => simp at h
    | cons y ys =>
        simp only [List.cons_append, par, ih ys (by simpa using h)]
        cases (x && y) <;> cases par xs ys <;> cases par b d <;> rfl

theorem par_replicate_false : ∀ (k : Nat) (v : BoolVec), par (List.replicate k false) v = false
  | 0,     _       => rfl
  | _ + 1, []      => rfl
  | k + 1, _ :: t  => by simp [List.replicate_succ, par, par_replicate_false k t]

/-- An indicator row reads one entry. -/
theorem par_indic : ∀ (n q : Nat) (v : BoolVec), v.length = n → par (indic n q) v = v.getD q false
  | 0,     _,     v, hv => by
      rw [List.length_eq_zero_iff.mp hv]; simp [indic, par]
  | n + 1, 0,     v, hv => by
      cases v with
      | nil => simp at hv
      | cons b t =>
          simp only [indic, par, par_replicate_false]
          cases b <;> simp
  | n + 1, q + 1, v, hv => by
      cases v with
      | nil => simp at hv
      | cons b t =>
          simp only [indic, par, par_indic n q t (by simpa using hv)]
          simp

theorem xorAll_cons (b : Bool) (t : List Bool) : xorAll (b :: t) = xor b (xorAll t) := by
  have gen : ∀ (l : List Bool) (a : Bool), l.foldl xor a = xor a (l.foldl xor false) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
        intro a
        rw [List.foldl_cons, List.foldl_cons, ih (xor a x), ih (xor false x), Bool.false_xor,
            Bool.xor_assoc]
  simp only [xorAll, List.foldl_cons, Bool.false_xor]
  exact gen t b

theorem par_singleton (x y : Bool) : par [x] [y] = (x && y) := by simp [par]

/-- A dot product of two `range`-indexed rows is the XOR of the pointwise ANDs. -/
theorem par_map_range (m : Nat) (f g : Nat → Bool) :
    par ((List.range m).map f) ((List.range m).map g)
      = xorAll ((List.range m).map (fun j => f j && g j)) := by
  induction m with
  | zero => simp [par, xorAll]
  | succ p ih =>
      rw [List.range_succ]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [par_append _ _ (by simp), xorAll_append_one, ih, par_singleton]

/-- **THE ANCILLA ROW MEETS THE PREFIX ROW IN EXACTLY TWO PLACES.**  `C_i`'s ancilla support is
`{a_{i-1}, a_i}`, so the dot picks up `x_i` and `x_{i+1}`, with out-of-range terms dropped. -/
theorem sel_two (m i : Nat) (F : Nat → Bool) :
    xorAll ((List.range m).map (fun j => ancIn i j && F j))
      = xor (if 1 ≤ i ∧ i - 1 < m then F (i - 1) else false) (if i < m then F i else false) := by
  induction m with
  | zero => simp [xorAll]
  | succ p ih =>
      rw [List.range_succ]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [xorAll_append_one, ih]
      by_cases h1 : p = i
      · subst h1
        simp only [ancIn, decide_true, Bool.or_true, Bool.true_and, List.map_cons, List.map_nil]
        split_ifs <;> first | (cases F p <;> cases F (p-1) <;> rfl) | omega
      · by_cases h2 : p + 1 = i
        · subst h2
          simp only [ancIn, decide_true, Bool.true_or, Bool.true_and, List.map_cons, List.map_nil,
            Nat.add_sub_cancel]
          split_ifs <;> first | (cases F p <;> rfl) | omega
        · have ha : ancIn i p = false := by
            simp [ancIn, show ¬(p + 1 = i) from h2, show ¬(p = i) from h1]
          simp only [ha, Bool.false_and, List.map_cons, List.map_nil]
          split_ifs <;> first | (cases F (i-1) <;> cases F i <;> rfl) | omega

/-- Specialised to the chain: `w - 1` ancillas, target index `i < w`.  The hypothesis
`xorAll hits = false` -- i.e. the target commutes with this Z-check -- is used in exactly ONE
branch, `i = w - 1`, where the ancilla `a_w` does not exist. -/
theorem par_ancRow_prefRow (w i : Nat) (hits : List Bool) (hw : hits.length = w) (hi : i < w)
    (hlast : xorAll hits = false) :
    par (ancRow (w - 1) i) (prefRow (w - 1) hits) = xor (xAt hits i) (xAt hits (i + 1)) := by
  have hxw : xAt hits w = false := by rw [← hw, xAt_length]; exact hlast
  rw [ancRow, prefRow, par_map_range, sel_two]
  by_cases h0 : i = 0
  · subst h0
    rw [if_neg (by omega : ¬(1 ≤ 0 ∧ 0 - 1 < w - 1)), xAt_zero, Bool.false_xor, Bool.false_xor]
    by_cases hw1 : (0 : Nat) < w - 1
    · rw [if_pos hw1]
    · rw [if_neg hw1]
      have hw1' : w = 1 := by omega
      rw [hw1'] at hxw
      exact hxw.symm
  · rw [if_pos (by omega : 1 ≤ i ∧ i - 1 < w - 1), show i - 1 + 1 = i from by omega]
    by_cases hl : i = w - 1
    · rw [if_neg (by omega : ¬(i < w - 1))]
      have : xAt hits (i + 1) = false := by
        rw [show i + 1 = w from by omega]; exact hxw
      rw [this]
    · rw [if_pos (by omega : i < w - 1)]

/-- Reading the `i`-th hit is reading the code row at the `i`-th support element. -/
theorem hitsOf_getD (S : List Nat) (h : BoolVec) (i : Nat) (hi : i < S.length) :
    (hitsOf S h).getD i false = h.getD (S.getD i 0) false := by
  have hS : S.getD i 0 = S[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  unfold hitsOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, hS]
  rfl

@[simp] theorem hitsOf_length (S : List Nat) (h : BoolVec) : (hitsOf S h).length = S.length := by
  simp [hitsOf]

/-- **THE THEOREM THE PARITY CORE WAS FOR: THE MERGED CODE IS A CSS CODE, FORALL CODE AND FORALL
TARGET.**

Hypotheses, and each is used:
  * `hws`  - the code is well-shaped (row lengths), to split every dot product at the data/ancilla
             boundary;
  * `hcss` - the code's own checks commute, for the padded-row case;
  * `hker` - the TARGET commutes with every Z-check (`|supp v n supp h|` even).  This is the one
             the construction is really about, and by `par_ancRow_prefRow` it is consumed in
             exactly one place: the last chain check, where the ancilla `a_w` does not exist.

No hypothesis on `S` beyond that: it need not be sorted, and the empty target is allowed (then the
merged code is the original one). -/
theorem mergeForLogical_css (c : CSSCode) (S : List Nat)
    (hws : c.well_shaped = true) (hcss : c.css_condition = true)
    (hker : ∀ h ∈ c.hz, xorAll (hitsOf S h) = false) :
    (mergeForLogical c S).css_condition = true := by
  rw [CSSCode.well_shaped, Bool.and_eq_true, matrix_has_n_cols, matrix_has_n_cols,
      List.all_eq_true, List.all_eq_true] at hws
  obtain ⟨hxr, hzr⟩ := hws
  rw [CSSCode.css_condition, orthogonal, List.all_eq_true] at hcss
  rw [CSSCode.css_condition, orthogonal, List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro b hb
  simp only [mergeForLogical, List.mem_map] at hb
  obtain ⟨h, hh, rfl⟩ := hb
  have hhlen : h.length = c.n := by have := hzr h hh; rwa [decide_eq_true_eq] at this
  simp only [mergeForLogical, List.mem_append, List.mem_map, List.mem_range] at ha
  simp only [Bool.not_eq_true']
  rcases ha with ⟨r, hr, rfl⟩ | ⟨i, hi, rfl⟩
  · -- the code's own X-check, padded with ancilla zeros
    have hrlen : r.length = c.n := by have := hxr r hr; rwa [decide_eq_true_eq] at this
    have hzero : dotBit r h = false := by
      have := (List.all_eq_true.mp (hcss r hr)) h hh
      rwa [Bool.not_eq_true'] at this
    rw [dotBit_eq_par, padF, par_append r h (by rw [hrlen, hhlen]), par_replicate_false,
        ← dotBit_eq_par, hzero]
    rfl
  · -- a chain check
    rw [dotBit_eq_par, chainRow,
        par_append _ h (by rw [indic_length, hhlen]),
        par_indic c.n _ h hhlen,
        par_ancRow_prefRow S.length i (hitsOf S h) (by simp) (by simpa using hi) (hker h hh),
        ← hitsOf_getD S h i (by simpa using hi)]
    rw [← Bool.xor_assoc]
    exact chain_overlap_even (hitsOf S h) i (by simpa using hi)

/-! ## Rung 3: the target lands in the merged stabilizer group. -/

/-- XOR of a Bool list is the parity of its `true` count. -/
theorem xorAll_eq_count_parity : ∀ (l : List Bool), xorAll l = decide (l.count true % 2 = 1)
  | []     => rfl
  | b :: t => by
      rw [xorAll_cons, xorAll_eq_count_parity t, List.count_cons]
      cases b
      · simp
      · simp only [beq_self_eq_true, if_true, decide_eq_true_eq, Bool.true_xor]
        rcases Nat.mod_two_eq_zero_or_one (t.count true) with hm | hm
        · have : (t.count true + 1) % 2 = 1 := by omega
          simp [this, hm]
        · have : (t.count true + 1) % 2 = 0 := by omega
          simp [this, hm]

/-- **EVERY ANCILLA COLUMN OF THE CHAIN-ROW PRODUCT IS ZERO.**  This is `count_ancIn` doing the work
it was written for: ancilla `a_j` sits in exactly the two checks `C_j` and `C_{j+1}`, so it cancels.
Hence the product of the chain checks is supported on the DATA only -- which is what makes the
merged stabilizer group contain the target itself, and not the target tensored with ancilla junk. -/
theorem ancRows_cancel (w j : Nat) (hj : j + 1 < w) :
    xorAll ((List.range w).map (fun i => ancIn i j)) = false := by
  rw [xorAll_eq_count_parity, count_ancIn]
  simp [show j < w from by omega, hj]

/-- ⚠ AND THE COLUMN PAST THE LAST GAP DOES NOT CANCEL -- it carries a single `true`.  That index
is not an ancilla (`mergeForLogical` allocates `|S| - 1` of them), so this is the reason the count
is what it is, stated rather than assumed. -/
theorem ancRows_do_not_cancel_past_the_end (w : Nat) (hw : 0 < w) :
    xorAll ((List.range w).map (fun i => ancIn i (w - 1))) = true := by
  rw [xorAll_eq_count_parity, count_ancIn]
  simp [show w - 1 < w from by omega, show ¬(w - 1 + 1 < w) from by omega]

/-! ## §4. THE FULL SYNDROME-EXTRACTION CIRCUIT OF THE MERGED CODE. -/

/-- The compiled per-round physical circuit of the ancilla system: data + surgery ancillas, one
syndrome ancilla per merged check, one CNOT per check-support element. -/
def mergeRound (c : CSSCode) (S : List Nat) : Round :=
  CSSCode.extractionRound (mergeForLogical c S)

/-- **THE EXTRACTION CIRCUIT MEASURES THE MERGED CODE'S OWN STABILIZERS - FORALL CODE, FORALL `S`.**

⚠ READ THE HYPOTHESIS.  This is `extractionRound_measures_code` applied to `mergeForLogical c S`,
and its only hypothesis is `well_shaped` — row LENGTHS.  So the content this module contributes is
exactly `mergeForLogical_well_shaped`, and the conclusion is "the generic extraction round of an
object measures that object's own rows".

It does NOT say the ancilla system is correct, and it does NOT mention the target.  See
`mergeRound_measures_is_blind_to_the_target` below for two degeneracies.  The content that
makes the merged object a CODE lives in `mergeForLogical_css` (§3b), which is where the
target's commutation hypothesis is actually consumed. -/
theorem mergeRound_measures (c : CSSCode) (S : List Nat) (hc : c.well_shaped = true) :
    Round.measuredDataObs
        ((mergeForLogical c S).n + (mergeForLogical c S).hx.length
          + (mergeForLogical c S).hz.length)
        (mergeForLogical c S).n (mergeRound c S)
      = (mergeForLogical c S).toStabilizers :=
  extractionRound_measures_code _ (mergeForLogical_well_shaped c S hc)

/-- **THE MEASUREMENT COUNT, IN CLOSED FORM, FORALL CODE AND FORALL TARGET.**  One syndrome
measurement per merged check: the code's own checks plus one per support element. -/
theorem mergeRound_meas_count (c : CSSCode) (S : List Nat) :
    measCountC (Round.ops (mergeRound c S)) = c.hx.length + S.length + c.hz.length := by
  rw [mergeRound, measCountC_round, CSSCode.extractionRound, extractionBlocks_length]
  simp [mergeForLogical]

/-- ⚠ **THE HEADLINE THEOREM IS BLIND TO THE TARGET, AND HERE IS THE PROOF.**

Two degeneracies, both instantiable in this file:

  1. it holds at `S = [2,4]`, a target for which `css_condition` is PROVED FALSE below
     (`merge_refuses_a_non_commuting_target`) — i.e. at an object that is not a code;
  2. it holds at the EMPTY target, where `mergeForLogical c [] ` adds no ancilla and no chain check.

So `mergeRound_measures` certifies the circuit-vs-code link and nothing about this construction.
Pinned as a theorem rather than a caveat so it cannot be quoted away. -/
theorem mergeRound_measures_is_blind_to_the_target :
    (mergeForLogical FormalRV.QEC.Algebraic.lpTiny [2, 4]).css_condition = false
    ∧ Round.measuredDataObs
        ((mergeForLogical FormalRV.QEC.Algebraic.lpTiny [2, 4]).n
          + (mergeForLogical FormalRV.QEC.Algebraic.lpTiny [2, 4]).hx.length
          + (mergeForLogical FormalRV.QEC.Algebraic.lpTiny [2, 4]).hz.length)
        (mergeForLogical FormalRV.QEC.Algebraic.lpTiny [2, 4]).n
        (mergeRound FormalRV.QEC.Algebraic.lpTiny [2, 4])
      = (mergeForLogical FormalRV.QEC.Algebraic.lpTiny [2, 4]).toStabilizers
    ∧ (mergeForLogical FormalRV.QEC.Algebraic.lpTiny []).n
        = FormalRV.QEC.Algebraic.lpTiny.n :=
  ⟨by decide, mergeRound_measures _ _ (by decide), rfl⟩

/-! ## §4b. THE Z SECTOR, BY DUALITY. -/

theorem par_comm : ∀ (u v : BoolVec), par u v = par v u
  | [],      []      => rfl
  | [],      _ :: _  => rfl
  | _ :: _,  []      => rfl
  | a :: as, b :: bs => by rw [par, par, par_comm as bs, Bool.and_comm]

theorem dotBit_comm (u v : BoolVec) : dotBit u v = dotBit v u := by
  rw [dotBit_eq_par, dotBit_eq_par, par_comm]

theorem orthogonal_iff (A B : BoolMat) :
    orthogonal A B = true ↔ ∀ a ∈ A, ∀ b ∈ B, dotBit a b = false := by
  rw [orthogonal, List.all_eq_true]
  constructor
  · intro h a ha b hb
    have := (List.all_eq_true.mp (h a ha)) b hb
    rwa [Bool.not_eq_true'] at this
  · intro h a ha
    rw [List.all_eq_true]
    intro b hb
    rw [Bool.not_eq_true']
    exact h a ha b hb

theorem orthogonal_comm (A B : BoolMat) : orthogonal A B = orthogonal B A := by
  rw [Bool.eq_iff_iff, orthogonal_iff, orthogonal_iff]
  constructor
  · intro h b hb a ha; rw [dotBit_comm]; exact h a ha b hb
  · intro h a ha b hb; rw [dotBit_comm]; exact h b hb a ha

/-- Exchanging the two sectors of a CSS code. -/
def swapSectors (c : CSSCode) : CSSCode := ⟨c.n, c.hz, c.hx⟩

@[simp] theorem swapSectors_css (c : CSSCode) :
    (swapSectors c).css_condition = c.css_condition :=
  orthogonal_comm c.hz c.hx

@[simp] theorem swapSectors_well_shaped (c : CSSCode) :
    (swapSectors c).well_shaped = c.well_shaped := by
  rw [CSSCode.well_shaped, CSSCode.well_shaped]
  exact Bool.and_comm _ _

/-- **THE Z-SECTOR ANCILLA SYSTEM, BY DUALITY.**  Measuring a Z-type logical is the X construction
run on the code with its sectors exchanged.  No new mathematics, and no new `decide`. -/
def mergeForLogicalZ (c : CSSCode) (S : List Nat) : CSSCode :=
  swapSectors (mergeForLogical (swapSectors c) S)

theorem mergeForLogicalZ_well_shaped (c : CSSCode) (S : List Nat) (hws : c.well_shaped = true) :
    (mergeForLogicalZ c S).well_shaped = true := by
  rw [mergeForLogicalZ, swapSectors_well_shaped]
  exact mergeForLogical_well_shaped _ S (by rw [swapSectors_well_shaped]; exact hws)

theorem mergeForLogicalZ_css (c : CSSCode) (S : List Nat)
    (hws : c.well_shaped = true) (hcss : c.css_condition = true)
    (hker : ∀ h ∈ c.hx, xorAll (hitsOf S h) = false) :
    (mergeForLogicalZ c S).css_condition = true := by
  rw [mergeForLogicalZ, swapSectors_css]
  exact mergeForLogical_css _ S (by rw [swapSectors_well_shaped]; exact hws)
    (by rw [swapSectors_css]; exact hcss) hker

/-! ## §4c. COMPOSITION — A SEQUENCE OF MEASUREMENTS, i.e. A PPM PROGRAM. -/

/-- One logical measurement of a PPM program: an X-type or a Z-type Pauli, by its support. -/
inductive MergeStep where
  | xMeas (S : List Nat)
  | zMeas (S : List Nat)
  deriving Repr, DecidableEq

/-- Applying one step deforms the code. -/
def stepCode (c : CSSCode) : MergeStep → CSSCode
  | .xMeas S => mergeForLogical c S
  | .zMeas S => mergeForLogicalZ c S

/-- The step's own side condition: the target commutes with the OPPOSITE sector's checks. -/
def StepOK (c : CSSCode) : MergeStep → Prop
  | .xMeas S => ∀ h ∈ c.hz, xorAll (hitsOf S h) = false
  | .zMeas S => ∀ h ∈ c.hx, xorAll (hitsOf S h) = false

instance decStepOK (c : CSSCode) : ∀ (st : MergeStep), Decidable (StepOK c st)
  | .xMeas S => inferInstanceAs (Decidable (∀ h ∈ c.hz, xorAll (hitsOf S h) = false))
  | .zMeas S => inferInstanceAs (Decidable (∀ h ∈ c.hx, xorAll (hitsOf S h) = false))

theorem stepCode_well_shaped (c : CSSCode) (st : MergeStep) (hws : c.well_shaped = true) :
    (stepCode c st).well_shaped = true := by
  cases st with
  | xMeas S => exact mergeForLogical_well_shaped c S hws
  | zMeas S => exact mergeForLogicalZ_well_shaped c S hws

theorem stepCode_css (c : CSSCode) (st : MergeStep)
    (hws : c.well_shaped = true) (hcss : c.css_condition = true) (ho : StepOK c st) :
    (stepCode c st).css_condition = true := by
  cases st with
  | xMeas S => exact mergeForLogical_css c S hws hcss ho
  | zMeas S => exact mergeForLogicalZ_css c S hws hcss ho

/-- **THE COMPILED CODE OF A WHOLE PPM PROGRAM** — one deformation per measurement, in order. -/
def mergeProgram (c : CSSCode) : List MergeStep → CSSCode
  | []      => c
  | st :: t => mergeProgram (stepCode c st) t

/-- Each step's side condition, checked against the code AS IT IS WHEN THAT STEP RUNS. -/
def ProgramOK : CSSCode → List MergeStep → Prop
  | _, []      => True
  | c, st :: t => StepOK c st ∧ ProgramOK (stepCode c st) t

instance decProgramOK : ∀ (c : CSSCode) (P : List MergeStep), Decidable (ProgramOK c P)
  | _, []      => inferInstanceAs (Decidable True)
  | c, st :: t => @instDecidableAnd _ _ (decStepOK c st) (decProgramOK (stepCode c st) t)

theorem mergeProgram_well_shaped :
    ∀ (P : List MergeStep) (c : CSSCode), c.well_shaped = true →
      (mergeProgram c P).well_shaped = true
  | [],      _, h => h
  | st :: t, c, h => mergeProgram_well_shaped t _ (stepCode_well_shaped c st h)

/-- **★★★★★★ AN ARBITRARY-LENGTH SEQUENCE OF LOGICAL MEASUREMENTS COMPILES TO A CSS CODE.**

∀ code, ∀ program, both sectors, arbitrary addresses.  This is the composition rung: because
`mergeForLogical_css` binds the CODE, the deformed code is a legitimate input to the next
measurement, and the induction is immediate. -/
theorem mergeProgram_css :
    ∀ (P : List MergeStep) (c : CSSCode), c.well_shaped = true → c.css_condition = true →
      ProgramOK c P → (mergeProgram c P).css_condition = true
  | [],      _, _,   hcss, _  => hcss
  | st :: t, c, hws, hcss, ho =>
      mergeProgram_css t _ (stepCode_well_shaped c st hws)
        (stepCode_css c st hws hcss ho.1) ho.2

/-- **AND ITS SYNDROME-EXTRACTION CIRCUIT MEASURES THE RIGHT THING, AT EVERY STEP.** -/
theorem mergeProgram_extraction_measures (c : CSSCode) (P : List MergeStep)
    (hws : c.well_shaped = true) :
    Round.measuredDataObs
        ((mergeProgram c P).n + (mergeProgram c P).hx.length + (mergeProgram c P).hz.length)
        (mergeProgram c P).n (CSSCode.extractionRound (mergeProgram c P))
      = (mergeProgram c P).toStabilizers :=
  extractionRound_measures_code _ (mergeProgram_well_shaped P c hws)

/-! ## §4d. ★★★★★★ THE RING-LEVEL BRIDGE — ADDRESSABLE COMPILATION.

`StepOK` is a GF(2) statement: for `lpproc` it is 495 checks over 1122 qubits, and any
`decide` on it must first materialise `lpproc.hz` from `liftMat` (555,390 Bool cells,
measured at 5m40s).  This section replaces it with a RING-LEVEL certificate.

For a MONOMIAL check row — which is every row an LP code built from a monomial seed has —
the lifted overlap with an arbitrary ring target is ONE MEMBERSHIP TEST PER RING COLUMN
(`hits_eq_ringHits`).  So the whole obligation is `|rows| × ℓ × |cols|` tests: `16,830` for
`lpproc`, measured at 15.8s including building the ring matrix — a 21× speedup, and the
lifted matrix is never built at all.

`stepOK_preserved` then shows a certificate survives EARLIER merges (a merge only appends
ancilla columns, which a data-supported target never reads), so an addressed PROGRAM
compiles, not just a single measurement. -/

/-! ## §A. XOR plumbing. -/

theorem xorAll_append (a b : List Bool) : xorAll (a ++ b) = xor (xorAll a) (xorAll b) := by
  induction a with
  | nil => simp [xorAll]
  | cons x t ih => rw [List.cons_append, xorAll_cons, xorAll_cons, ih, Bool.xor_assoc]

theorem xorAll_flatMap {α : Type} (f : α → List Bool) : ∀ (l : List α),
    xorAll (l.flatMap f) = xorAll (l.map (fun a => xorAll (f a)))
  | []     => rfl
  | a :: t => by
      rw [List.flatMap_cons, xorAll_append, List.map_cons, xorAll_cons, xorAll_flatMap f t]

/-- An indicator list's XOR is the parity of the count. -/
theorem xorAll_map_countP {α : Type} (p : α → Bool) : ∀ (l : List α),
    xorAll (l.map p) = decide (l.countP p % 2 = 1)
  | []     => rfl
  | a :: t => by
      rw [List.map_cons, xorAll_cons, xorAll_map_countP p t, List.countP_cons]
      rcases Nat.mod_two_eq_zero_or_one (t.countP p) with hm | hm <;>
        by_cases hp : p a <;>
          simp [hp, hm] <;> omega

theorem xorAll_map_const_false {α : Type} : ∀ (l : List α),
    xorAll (l.map (fun _ => false)) = false
  | []     => rfl
  | _ :: t => by rw [List.map_cons, xorAll_cons, xorAll_map_const_false t]; rfl

/-- A `Nodup` list's indicator XOR is a membership test. -/
theorem xorAll_map_eq_mem : ∀ (b : List Nat) (k : Nat), b.Nodup →
    xorAll (b.map (fun x => decide (x = k))) = decide (k ∈ b)
  | [],     _, _  => rfl
  | x :: t, k, hn => by
      rw [List.map_cons, xorAll_cons, xorAll_map_eq_mem t k (List.Nodup.of_cons hn)]
      by_cases hxk : x = k
      · subst hxk
        have hnx : x ∉ t := (List.nodup_cons.mp hn).1
        simp [hnx]
      · simp [hxk, Ne.symm hxk]

/-! ## §B. (L1) Indexing a lifted row. -/

theorem liftrow_getD (ℓ : Nat) (prow : List Circ) (r c s : Nat) (hr : r < ℓ) (hs : s < ℓ)
    (hc : c < prow.length) :
    ((prow.map (fun e => circulant ℓ e)).flatMap (fun blk => blk.getD r [])).getD (c * ℓ + s) false
      = (prow.getD c []).contains ((s + ℓ - r) % ℓ) := by
  rw [liftRow_flatMap ℓ prow r]
  have huni : ∀ a ∈ prow, ((circulant ℓ a).getD r []).length = ℓ :=
    fun a _ => circulant_row_length ℓ a r hr
  have hget : prow[c]? = some (prow.getD c []) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
  have hidx := getElem?_flatMap_uniform (fun e => (circulant ℓ e).getD r []) ℓ prow huni c s
    (prow.getD c []) hs hget
  rw [List.getD_eq_getElem?_getD, hidx]
  simp only [circulant_getD_row ℓ (prow.getD c []) r hr, Nat.mod_eq_of_lt hr,
    List.getElem?_map, List.getElem?_range hs]
  rfl

/-! ## §C. The ring-level checker and the bridge. -/

/-- The GF(2) support of a ring target. -/
def ringSupport (ℓ : Nat) (u : List Circ) : List Nat :=
  (List.range u.length).flatMap (fun c => (u.getD c []).map (fun x => c * ℓ + x))

/-- One ring check row's hit count against a ring target, at lift shift `r`. -/
def ringHitsAt (ℓ : Nat) (e u : List Circ) (r : Nat) : Nat :=
  (List.range u.length).countP (fun c =>
    !(e.getD c []).isEmpty && (u.getD c []).contains (((e.getD c []).headD 0 + r) % ℓ))

/-- Well-formed ring target: every block reduced and duplicate-free. -/
def RingTargetOK (ℓ : Nat) (u : List Circ) : Prop :=
  ∀ b ∈ u, b.Nodup ∧ ∀ x ∈ b, x < ℓ

instance decRingTargetOK (ℓ : Nat) (u : List Circ) : Decidable (RingTargetOK ℓ u) :=
  inferInstanceAs (Decidable (∀ b ∈ u, b.Nodup ∧ ∀ x ∈ b, x < ℓ))

/-- **★★★★★★ THE BRIDGE.**  The lifted overlap of a MONOMIAL check row with a ring target is the
ring-level hit count: one membership test per ring column, at every lift shift.  No GF(2), and the
lifted matrix is never built. -/
theorem hits_eq_ringHits (ℓ : Nat) (e u : List Circ) (r : Nat) (hr : r < ℓ)
    (hlen : u.length ≤ e.length) (hu : RingTargetOK ℓ u) (he : MonomialRow ℓ e) :
    xorAll ((ringSupport ℓ u).map
        (fun q => ((e.map (fun z => circulant ℓ z)).flatMap (fun blk => blk.getD r [])).getD q false))
      = decide (ringHitsAt ℓ e u r % 2 = 1) := by
  rw [ringSupport, List.map_flatMap, xorAll_flatMap, ringHitsAt, ← xorAll_map_countP]
  congr 1
  apply List.map_congr_left
  intro c hc
  have hcu : c < u.length := List.mem_range.mp hc
  have hce : c < e.length := lt_of_lt_of_le hcu hlen
  have hub := hu (u.getD c []) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcu]; exact List.getElem_mem hcu)
  have heb := he (e.getD c []) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hce]; exact List.getElem_mem hce)
  rw [List.map_map]
  rcases heb with hnil | ⟨m, hm, hmono⟩
  · -- zero check entry: no hits at all
    have hzero : ∀ x ∈ (u.getD c []),
        ((fun q => ((e.map (fun z => circulant ℓ z)).flatMap
            (fun blk => blk.getD r [])).getD q false) ∘ (fun x => c * ℓ + x)) x = false := by
      intro x hx
      have hxl : x < ℓ := hub.2 x hx
      simp only [Function.comp_def]
      rw [liftrow_getD ℓ e r c x hr hxl hce, hnil]
      rfl
    rw [List.map_congr_left hzero, xorAll_map_const_false, hnil]
    rfl
  · -- monomial check entry: exactly the membership test
    have hkey : ∀ x ∈ (u.getD c []),
        ((fun q => ((e.map (fun z => circulant ℓ z)).flatMap
            (fun blk => blk.getD r [])).getD q false) ∘ (fun x => c * ℓ + x)) x
          = decide (x = (m + r) % ℓ) := by
      intro x hx
      have hxl : x < ℓ := hub.2 x hx
      simp only [Function.comp_def]
      rw [liftrow_getD ℓ e r c x hr hxl hce, hmono]
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      exact shift_pins ℓ m r x hm hr hxl
    rw [List.map_congr_left hkey, xorAll_map_eq_mem _ _ hub.1, hmono]
    simp

/-- **THE RING-LEVEL COMMUTATION CHECKER.**  `|checks| × ℓ × |cols|` membership tests. -/
def ringCommutesB (ℓ : Nat) (checks : List (List Circ)) (u : List Circ) : Bool :=
  checks.all (fun e => (List.range ℓ).all (fun r => ringHitsAt ℓ e u r % 2 == 0))

/-- **★★★★★★ THE SOUNDNESS THEOREM.**  A ring-level check discharges the GF(2) obligation
`StepOK`, at every lift size and every target. -/
theorem stepOK_of_ringCommutes (ℓ : Nat) (A : List (List Circ)) (rA nA : Nat) (u : List Circ)
    (hu : RingTargetOK ℓ u)
    (hmono : ∀ e ∈ lpRingHz ℓ A rA nA, MonomialRow ℓ e)
    (hlen : ∀ e ∈ lpRingHz ℓ A rA nA, u.length ≤ e.length)
    (h : ringCommutesB ℓ (lpRingHz ℓ A rA nA) u = true) :
    StepOK (liftedProduct ℓ A rA nA) (.xMeas (ringSupport ℓ u)) := by
  intro hrow hmem
  rw [show (liftedProduct ℓ A rA nA).hz = liftMat ℓ (lpRingHz ℓ A rA nA) from rfl,
      mem_liftMat] at hmem
  obtain ⟨e, he, r, hr, rfl⟩ := hmem
  rw [hitsOf, hits_eq_ringHits ℓ e u r hr (hlen e he) hu (hmono e he)]
  have := (List.all_eq_true.mp ((List.all_eq_true.mp h) e he)) r (List.mem_range.mpr hr)
  rw [beq_iff_eq] at this
  rw [decide_eq_false]
  omega

/-- **A CERTIFICATE SURVIVES EARLIER MEASUREMENTS.**  A merge only APPENDS ancilla columns to the
Z-checks, and a data-supported target never reads them.  So a certificate proved against the
original code still discharges the obligation after any number of prior merges — which is what
makes an addressable PROGRAM compile, not just a single measurement. -/
theorem stepOK_preserved (c : CSSCode) (S S' : List Nat) (hws : c.well_shaped = true)
    (hS : ∀ q ∈ S, q < c.n) (h : StepOK c (.xMeas S)) :
    StepOK (mergeForLogical c S') (.xMeas S) := by
  rw [CSSCode.well_shaped, Bool.and_eq_true, matrix_has_n_cols, matrix_has_n_cols,
      List.all_eq_true, List.all_eq_true] at hws
  intro hrow hmem
  simp only [mergeForLogical, List.mem_map] at hmem
  obtain ⟨hz, hhz, rfl⟩ := hmem
  have hlen : hz.length = c.n := by
    have := hws.2 hz hhz; rwa [decide_eq_true_eq] at this
  have heq : hitsOf S (hz ++ prefRow (S'.length - 1) (hitsOf S' hz)) = hitsOf S hz := by
    unfold hitsOf
    apply List.map_congr_left
    intro q hq
    have : q < hz.length := by rw [hlen]; exact hS q hq
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left this]
  rw [heq]
  exact h hz hhz

/-- **★★★★★★ AN ADDRESSABLE, RING-CERTIFIED LOGICAL FAMILY.**  Index → a certified measurement.
Every obligation is a FIELD, so it travels with the object and cannot evaporate. -/
structure RingBasis (ℓ : Nat) (A : List (List Circ)) (rA nA : Nat) where
  targets : List (List Circ)
  wf   : ∀ u ∈ targets, RingTargetOK ℓ u
  mono : ∀ e ∈ lpRingHz ℓ A rA nA, MonomialRow ℓ e
  fits : ∀ u ∈ targets, ∀ e ∈ lpRingHz ℓ A rA nA, u.length ≤ e.length
  cert : ∀ u ∈ targets, ringCommutesB ℓ (lpRingHz ℓ A rA nA) u = true

variable {ℓ : Nat} {A : List (List Circ)} {rA nA : Nat}

/-- The ring target at an address. -/
def RingBasis.target (B : RingBasis ℓ A rA nA) (i : Nat) : List Circ := B.targets.getD i []

/-- **THE ADDRESS → MEASUREMENT MAP.** -/
def RingBasis.step (B : RingBasis ℓ A rA nA) (i : Nat) : MergeStep :=
  .xMeas (ringSupport ℓ (B.target i))

/-- **EVERY ADDRESS COMPILES** — the GF(2) obligation, from the ring certificate. -/
theorem RingBasis.stepOK (B : RingBasis ℓ A rA nA) (i : Nat) (hi : i < B.targets.length) :
    StepOK (liftedProduct ℓ A rA nA) (B.step i) := by
  have hmem : B.target i ∈ B.targets := by
    rw [RingBasis.target, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  exact stepOK_of_ringCommutes ℓ A rA nA _ (B.wf _ hmem) B.mono
    (fun e he => B.fits _ hmem e he) (B.cert _ hmem)

/-- A whole program of addresses satisfies `ProgramOK`: the head against the original code, every
tail step by `stepOK_preserved`. -/
theorem programOK_of_stepOK : ∀ (Ss : List (List Nat)) (c : CSSCode), c.well_shaped = true →
    (∀ S ∈ Ss, ∀ q ∈ S, q < c.n) → (∀ S ∈ Ss, StepOK c (.xMeas S)) →
    ProgramOK c (Ss.map (fun S => MergeStep.xMeas S))
  | [],      _, _,   _,    _   => trivial
  | S :: t,  c, hws, hbnd, hok => by
      refine ⟨hok S (List.mem_cons_self ..), ?_⟩
      refine programOK_of_stepOK t (mergeForLogical c S)
        (mergeForLogical_well_shaped c S hws) ?_ ?_
      · intro S' hS' q hq
        have := hbnd S' (List.mem_cons_of_mem _ hS') q hq
        show q < c.n + (S.length - 1)
        omega
      · intro S' hS'
        exact stepOK_preserved c S' S hws
          (fun q hq => hbnd S' (List.mem_cons_of_mem _ hS') q hq)
          (hok S' (List.mem_cons_of_mem _ hS'))

/-! ## §4e. ★★★★★★ THE ANCILLA GRAPH IS A FREE PARAMETER.

§3's construction hardwires a PATH: check `C_i` touches ancillas `a_{i-1}, a_i`.  That was one
choice, and measurement says it is the WORST one.

The real structure is: VERTICES are the X-checks (one data qubit each), EDGES are the ancillas.  The
product over all vertices gives every data qubit once and every edge TWICE, so it equals the target
for ANY connected graph.  What varies is the trade-off

    X-check weight     =  1 + max degree of the graph
    Z-extension weight =  how many edges repair one check  (for two hits: their distance)

A path minimises the first and maximises the second.  Measured on `lpproc` with a weight-22 target
(`.recycle_design/validate_lp_tree_ancilla.py`), at a CONSTANT 21 ancillas:

      path (§3)              X 8   Z 24   degree 24
      2-ary balanced tree    X 8   Z 14   degree 14
      5-ary balanced tree    X 8   Z 12   degree 12     <- best
      star                   X 22  Z 10   degree 22

against Ext. Data Table 3's degree 10 for `lpproc`.  So most of the degree gap was the graph, not
the method.  (The star reaches Z-weight 10 exactly, but pays 22 on the X side.)

This section makes the graph a parameter.  `mergeGraph_css` needs only `BoundarySolves` — the graph
never appears in the proof — so swapping path for tree is a drop-in change, not a re-derivation. -/

/-- Ancilla row of check `i`: which of the `ne` ancillas it touches. -/
def ancRowG (ne : Nat) (inc : Nat → Nat → Bool) (i : Nat) : BoolVec := (List.range ne).map (inc i)

/-- A Z-check's ancilla extension, as an indicator over the `ne` ancillas. -/
def solRow (ne : Nat) (g : Nat → Bool) : BoolVec := (List.range ne).map g

@[simp] theorem ancRowG_length (ne inc i) : (ancRowG ne inc i).length = ne := by simp [ancRowG]
@[simp] theorem solRow_length (ne g) : (solRow ne g).length = ne := by simp [solRow]

/-- The ancilla-side overlap is the pointwise AND, XORed — for ANY graph. -/
theorem par_ancRowG_solRow (ne : Nat) (inc : Nat → Nat → Bool) (i : Nat) (g : Nat → Bool) :
    par (ancRowG ne inc i) (solRow ne g)
      = xorAll ((List.range ne).map (fun e => inc i e && g e)) :=
  par_map_range ne (inc i) g

/-- **THE MERGED CODE OVER AN ARBITRARY ANCILLA GRAPH.**  `inc` is the check/ancilla incidence and
`sol h` is the ancilla set that repairs Z-check `h`.  The path construction of §3 is the instance
`inc = ancIn`, `sol h = fun e => xAt (hitsOf S h) (e+1)`. -/
def mergeGraph (c : CSSCode) (S : List Nat) (ne : Nat) (inc : Nat → Nat → Bool)
    (sol : BoolVec → Nat → Bool) : CSSCode :=
  { n  := c.n + ne
    hx := c.hx.map (padF ne)
            ++ (List.range S.length).map
                 (fun i => indic c.n (S.getD i 0) ++ ancRowG ne inc i)
    hz := c.hz.map (fun h => h ++ solRow ne (sol h)) }

/-- **THE BOUNDARY CONDITION.**  `sol h` must have GF(2) boundary equal to `h`'s hit pattern.  On a
tree this has a unique computable solution; on a path it is the prefix sums.  It is the ONLY thing
the CSS proof needs about the graph. -/
def BoundarySolves (S : List Nat) (ne : Nat) (inc : Nat → Nat → Bool)
    (sol : BoolVec → Nat → Bool) (hz : BoolMat) : Prop :=
  ∀ h ∈ hz, ∀ i, i < S.length →
    xor ((hitsOf S h).getD i false)
        (xorAll ((List.range ne).map (fun e => inc i e && sol h e))) = false

/-- **★★★★★★ THE MERGED CODE IS A CSS CODE, FOR ANY ANCILLA GRAPH.**

The graph enters only through `BoundarySolves`.  A path, a balanced tree and a star are all
instances, and swapping between them changes no proof — which is what makes the degree a free
parameter rather than a re-derivation. -/
theorem mergeGraph_css (c : CSSCode) (S : List Nat) (ne : Nat) (inc : Nat → Nat → Bool)
    (sol : BoolVec → Nat → Bool)
    (hws : c.well_shaped = true) (hcss : c.css_condition = true)
    (hb : BoundarySolves S ne inc sol c.hz) :
    (mergeGraph c S ne inc sol).css_condition = true := by
  rw [CSSCode.well_shaped, Bool.and_eq_true, matrix_has_n_cols, matrix_has_n_cols,
      List.all_eq_true, List.all_eq_true] at hws
  obtain ⟨hxr, hzr⟩ := hws
  rw [CSSCode.css_condition, orthogonal, List.all_eq_true] at hcss
  rw [CSSCode.css_condition, orthogonal, List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro b hb'
  simp only [mergeGraph, List.mem_map] at hb'
  obtain ⟨h, hh, rfl⟩ := hb'
  have hhlen : h.length = c.n := by have := hzr h hh; rwa [decide_eq_true_eq] at this
  simp only [mergeGraph, List.mem_append, List.mem_map, List.mem_range] at ha
  simp only [Bool.not_eq_true']
  rcases ha with ⟨r, hr, rfl⟩ | ⟨i, hi, rfl⟩
  · have hrlen : r.length = c.n := by have := hxr r hr; rwa [decide_eq_true_eq] at this
    have hzero : dotBit r h = false := by
      have := (List.all_eq_true.mp (hcss r hr)) h hh
      rwa [Bool.not_eq_true'] at this
    rw [dotBit_eq_par, padF, par_append r h (by rw [hrlen, hhlen]), par_replicate_false,
        ← dotBit_eq_par, hzero]
    rfl
  · rw [dotBit_eq_par, par_append _ h (by rw [indic_length, hhlen]),
        par_indic c.n _ h hhlen, par_ancRowG_solRow, ← hitsOf_getD S h i hi]
    exact hb h hh i hi

/-- **THE PATH CONSTRUCTION OF §3 IS THE PATH INSTANCE OF §4e** — definitionally.  So every theorem
proved about `mergeForLogical` is a theorem about one choice of ancilla graph, and the tree variants
measured above are available without touching any proof. -/
theorem mergeForLogical_eq_mergeGraph (c : CSSCode) (S : List Nat) :
    mergeForLogical c S
      = mergeGraph c S (S.length - 1) ancIn (fun h e => xAt (hitsOf S h) (e + 1)) := rfl

/-! ## §4f. ★★★★★★ THE CERTIFICATE IS LINEAR — ARBITRARY MULTI-QUBIT `P̄` IS FREE.

Everything above certifies ONE target.  The paper's processor instruction is an ARBITRARY
`k_proc`-qubit logical Pauli (main.tex:445), and gate teleportation's measurement is the two-body
`Z̄_a Z̄_m` — both are PRODUCTS of basis logicals.

The hit COUNT is not additive, but its PARITY is: membership in a symmetric difference is the XOR of
memberships, so `ringHitsAt` mod 2 adds.  Hence `ringCommutesB` is closed under blockwise XOR, and a
product of certified logicals is certified with no new computation.

This is what makes mixed-weight, many-qubit targets cost the same as single-qubit ones — the
certificate is `15 × 33 × 34` membership tests regardless of `|P̄|`, as measured across all four
codes in `.recycle_design/validate_lp_ring_scale.py`. -/

/-- Parity of a `countP` is additive over XOR of predicates. -/
theorem countP_xor_parity {α : Type} (p q : α → Bool) : ∀ (l : List α),
    l.countP (fun c => xor (p c) (q c)) % 2 = (l.countP p + l.countP q) % 2
  | []     => rfl
  | a :: t => by
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      have ih := countP_xor_parity p q t
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

/-- Blockwise symmetric difference of two ring elements. -/
def circXor (ℓ : Nat) (p q : Circ) : Circ :=
  (List.range ℓ).filter (fun e => xor (p.contains e) (q.contains e))

theorem circXor_contains (ℓ : Nat) (p q : Circ) (x : Nat) (hx : x < ℓ) :
    (circXor ℓ p q).contains x = xor (p.contains x) (q.contains x) := by
  simp only [circXor, List.contains_eq_mem, List.mem_filter, List.mem_range]
  simp [hx]
  cases decide (x ∈ p) <;> cases decide (x ∈ q) <;> rfl

/-- Blockwise XOR of two ring vectors, over `nc` ring columns. -/
def ringXor (ℓ nc : Nat) (u v : List Circ) : List Circ :=
  (List.range nc).map (fun c => circXor ℓ (u.getD c []) (v.getD c []))

/-- **★★★★★★ THE RING CERTIFICATE IS LINEAR.**  The hit PARITY of an XOR of targets is the XOR of
their hit parities — so a product of certified logical operators is certified for free, and an
ARBITRARY multi-qubit logical Pauli needs no new machinery. -/
theorem ringHitsAt_xor (ℓ nc : Nat) (e u v : List Circ) (r : Nat) (hℓ : 0 < ℓ)
    (hu : u.length = nc) (hv : v.length = nc) :
    ringHitsAt ℓ e (ringXor ℓ nc u v) r % 2
      = (ringHitsAt ℓ e u r + ringHitsAt ℓ e v r) % 2 := by
  unfold ringHitsAt
  rw [show (ringXor ℓ nc u v).length = nc from by simp [ringXor], hu, hv,
      ← countP_xor_parity]
  refine congrArg (· % 2) (List.countP_congr ?_)
  intro c hc
  have hcn : c < nc := List.mem_range.mp hc
  have hg : (ringXor ℓ nc u v).getD c [] = circXor ℓ (u.getD c []) (v.getD c []) := by
    rw [ringXor, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hcn]; rfl
  rw [hg, circXor_contains ℓ _ _ _ (Nat.mod_lt _ hℓ)]
  cases (e.getD c []).isEmpty <;>
    cases (u.getD c []).contains (((e.getD c []).headD 0 + r) % ℓ) <;>
      cases (v.getD c []).contains (((e.getD c []).headD 0 + r) % ℓ) <;> rfl

/-- **★★★★★ HENCE THE CERTIFICATE IS CLOSED UNDER PRODUCTS.**  If two ring targets each commute
with every check, so does their product — so an ARBITRARY multi-qubit logical Pauli, being a product
of basis logicals, is certified for free.  This is what makes `Z̄_a Z̄_m` (gate teleportation's
measurement) and the paper's arbitrary `P̄` cost nothing extra. -/
theorem ringCommutesB_xor (ℓ nc : Nat) (checks : List (List Circ)) (u v : List Circ) (hℓ : 0 < ℓ)
    (hu : u.length = nc) (hv : v.length = nc)
    (h1 : ringCommutesB ℓ checks u = true) (h2 : ringCommutesB ℓ checks v = true) :
    ringCommutesB ℓ checks (ringXor ℓ nc u v) = true := by
  rw [ringCommutesB, List.all_eq_true]
  intro e he
  rw [List.all_eq_true]
  intro r hr
  have a1 := (List.all_eq_true.mp ((List.all_eq_true.mp h1) e he)) r hr
  have a2 := (List.all_eq_true.mp ((List.all_eq_true.mp h2) e he)) r hr
  rw [beq_iff_eq] at a1 a2 ⊢
  rw [ringHitsAt_xor ℓ nc e u v r hℓ hu hv]
  omega

/-! ## §4g. ★★★★★★ THE CONNECTOR — AN ADDRESS LIST BECOMES A CERTIFIED MEASUREMENT.

The last piece of plumbing.  A PPM statement names a set of logical WIRES; the compiler must turn
that into a ring target with its obligation discharged.  By §4f the certificate is linear, so the
product target of any address list is certified with no new computation — including the empty
product, which is the zero target.

`RingFamily` is SECTOR-GENERIC: pass `lpRingHz` for X-type targets and `lpRingHx` for Z-type ones,
so one structure serves both sides.  Gate teleportation's `Z̄_a Z̄_m` is the Z-side instance with a
two-address list. -/

/-- The zero ring vector over `nc` columns. -/
def zeroRing (nc : Nat) : List Circ := List.replicate nc []

@[simp] theorem zeroRing_length (nc : Nat) : (zeroRing nc).length = nc := by simp [zeroRing]

theorem zeroRing_getD (nc c : Nat) : (zeroRing nc).getD c [] = [] := by
  rw [zeroRing, List.getD_eq_getElem?_getD]
  cases h : (List.replicate nc ([] : Circ))[c]? with
  | none => rfl
  | some x =>
      have := List.eq_of_mem_replicate (List.mem_of_getElem? h)
      simp [this]

theorem zeroRing_getElem (nc c : Nat) : (zeroRing nc)[c]?.getD [] = ([] : Circ) := by
  rw [zeroRing]
  cases h : (List.replicate nc ([] : Circ))[c]? with
  | none => rfl
  | some x => simp [List.eq_of_mem_replicate (List.mem_of_getElem? h)]

/-- The empty target commutes with everything: it is hit nowhere. -/
theorem ringCommutesB_zero (ℓ nc : Nat) (checks : List (List Circ)) :
    ringCommutesB ℓ checks (zeroRing nc) = true := by
  rw [ringCommutesB, List.all_eq_true]
  intro e _
  rw [List.all_eq_true]
  intro r _
  have : ringHitsAt ℓ e (zeroRing nc) r = 0 := by
    rw [ringHitsAt, List.countP_eq_zero]
    intro c _
    simp [zeroRing_getElem]
  rw [this]
  rfl

@[simp] theorem ringXor_length (ℓ nc u v) : (ringXor ℓ nc u v).length = nc := by simp [ringXor]

/-- The product of a list of ring targets. -/
def ringXorFold (ℓ nc : Nat) (ts : List (List Circ)) : List Circ :=
  ts.foldl (fun acc t => ringXor ℓ nc acc t) (zeroRing nc)

/-- **★★★★★★ A PRODUCT OF CERTIFIED TARGETS IS CERTIFIED.**  So a PPM statement naming any set of
logical qubits compiles with no new computation — this is what turns an ADDRESS LIST into a verified
measurement. -/
theorem ringCommutesB_fold (ℓ nc : Nat) (checks : List (List Circ)) (hℓ : 0 < ℓ) :
    ∀ (ts : List (List Circ)), (∀ t ∈ ts, t.length = nc) →
      (∀ t ∈ ts, ringCommutesB ℓ checks t = true) →
      ringCommutesB ℓ checks (ringXorFold ℓ nc ts) = true := by
  have gen : ∀ (ts : List (List Circ)) (acc : List Circ), acc.length = nc →
      ringCommutesB ℓ checks acc = true →
      (∀ t ∈ ts, t.length = nc) → (∀ t ∈ ts, ringCommutesB ℓ checks t = true) →
      ringCommutesB ℓ checks (ts.foldl (fun a t => ringXor ℓ nc a t) acc) = true := by
    intro ts
    induction ts with
    | nil => intro acc _ hacc _ _; exact hacc
    | cons t rest ih =>
        intro acc hal hacc hlen hcert
        refine ih _ (by simp) ?_ (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
          (fun x hx => hcert x (List.mem_cons_of_mem _ hx))
        exact ringCommutesB_xor ℓ nc checks acc t hℓ hal
          (hlen t (List.mem_cons_self ..)) hacc (hcert t (List.mem_cons_self ..))
  intro ts hlen hcert
  exact gen ts (zeroRing nc) (by simp) (ringCommutesB_zero ℓ nc checks) hlen hcert

/-- **A SECTOR-GENERIC CERTIFIED FAMILY.**  `checks` is `lpRingHz` for X-type targets and `lpRingHx`
for Z-type ones, so one structure serves both sides of the code. -/
structure RingFamily (ℓ : Nat) (checks : List (List Circ)) (nc : Nat) where
  targets : List (List Circ)
  wf   : ∀ u ∈ targets, RingTargetOK ℓ u
  len  : ∀ u ∈ targets, u.length = nc
  cert : ∀ u ∈ targets, ringCommutesB ℓ checks u = true

variable {ℓ : Nat} {checks : List (List Circ)} {nc : Nat}

/-- Address → target, with out-of-range addresses reading the zero target. -/
def RingFamily.at (F : RingFamily ℓ checks nc) (i : Nat) : List Circ :=
  if i < F.targets.length then F.targets.getD i [] else zeroRing nc

theorem RingFamily.at_len (F : RingFamily ℓ checks nc) (i : Nat) : (F.at i).length = nc := by
  rw [RingFamily.at]
  split
  · rename_i h
    exact F.len _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
                      exact List.getElem_mem h)
  · simp

theorem RingFamily.at_cert (F : RingFamily ℓ checks nc) (i : Nat) :
    ringCommutesB ℓ checks (F.at i) = true := by
  rw [RingFamily.at]
  split
  · rename_i h
    exact F.cert _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
                       exact List.getElem_mem h)
  · exact ringCommutesB_zero ℓ nc checks

/-- **★★★★★★ AN ADDRESS LIST COMPILES TO A CERTIFIED TARGET.**  Give the wires a PPM statement
names, as addresses into a certified family; the product target is certified. -/
def RingFamily.compile (F : RingFamily ℓ checks nc) (addrs : List Nat) : List Circ :=
  ringXorFold ℓ nc (addrs.map F.at)

theorem RingFamily.compile_length {ℓ : Nat} {checks : List (List Circ)} {nc : Nat}
    (F : RingFamily ℓ checks nc) (addrs : List Nat) : (F.compile addrs).length = nc := by
  rw [RingFamily.compile, ringXorFold]
  have gen : ∀ (ts : List (List Circ)) (acc : List Circ), acc.length = nc →
      (ts.foldl (fun a t => ringXor ℓ nc a t) acc).length = nc := by
    intro ts
    induction ts with
    | nil => intro acc h; exact h
    | cons t rest ih => intro acc _; exact ih _ (by simp)
  exact gen _ _ (by simp)

theorem RingFamily.compile_cert (F : RingFamily ℓ checks nc) (hℓ : 0 < ℓ) (addrs : List Nat) :
    ringCommutesB ℓ checks (F.compile addrs) = true := by
  refine ringCommutesB_fold ℓ nc checks hℓ _ ?_ ?_ <;>
    · intro t ht
      rw [List.mem_map] at ht
      obtain ⟨i, _, rfl⟩ := ht
      first | exact F.at_len i | exact F.at_cert i

theorem zeroRing_targetOK (ℓ nc : Nat) : RingTargetOK ℓ (zeroRing nc) := by
  intro b hb
  rw [zeroRing] at hb
  rw [List.eq_of_mem_replicate hb]
  exact ⟨List.nodup_nil, by simp⟩

/-- A symmetric difference is always a reduced, duplicate-free ring element — it is a filter of
`range ℓ`. -/
theorem ringXor_targetOK (ℓ nc : Nat) (u v : List Circ) : RingTargetOK ℓ (ringXor ℓ nc u v) := by
  intro b hb
  rw [ringXor, List.mem_map] at hb
  obtain ⟨c, _, rfl⟩ := hb
  refine ⟨List.Nodup.filter _ (List.nodup_range), ?_⟩
  intro x hx
  rw [circXor, List.mem_filter, List.mem_range] at hx
  exact hx.1

/-- **★★★★★ A COMPILED ADDRESS LIST IS ALWAYS WELL-FORMED.**  So `RingFamily.compile` carries NO
side condition: any list of addresses yields a target that is both well-formed and certified. -/
theorem RingFamily.compile_targetOK {ℓ : Nat} {checks : List (List Circ)} {nc : Nat}
    (F : RingFamily ℓ checks nc) (addrs : List Nat) :
    RingTargetOK ℓ (F.compile addrs) := by
  rw [RingFamily.compile, ringXorFold]
  have gen : ∀ (ts : List (List Circ)) (acc : List Circ), RingTargetOK ℓ acc →
      RingTargetOK ℓ (ts.foldl (fun a t => ringXor ℓ nc a t) acc) := by
    intro ts
    induction ts with
    | nil => intro acc h; exact h
    | cons t rest ih => intro acc _; exact ih _ (ringXor_targetOK ℓ nc acc t)
  exact gen _ _ (zeroRing_targetOK ℓ nc)

/-! ## §5. INSTANCES - the compiled artifact at a real code. -/

/-- The support of `lpTiny`'s first X-logical: qubits 2 and 3. -/
def lpTinyTarget : List Nat := [2, 3]

/-- **THE COMPILED MERGED CODE IS A VALID CSS CODE.**  16 qubits (15 data + 1 ancilla), `6 + 2 = 8`
X-checks, 6 Z-checks - and `css_condition` holds, so the assembly really is a code and not merely a
shape.  (`decide`, on a closed 16-column instance; the forall-parameter content is §1's parity
core, which is what makes it hold in general.) -/
theorem lpTiny_merged_is_a_css_code :
    (mergeForLogical FormalRV.QEC.Algebraic.lpTiny lpTinyTarget).n = 16
    ∧ (mergeForLogical FormalRV.QEC.Algebraic.lpTiny lpTinyTarget).well_shaped = true
    ∧ (mergeForLogical FormalRV.QEC.Algebraic.lpTiny lpTinyTarget).css_condition = true := by
  decide

/-- NEGATIVE CONTROL.  A target that does NOT commute with the code's Z-checks produces a merged
object that FAILS `css_condition`.  So the theorem above is attributable to the target being a
genuine logical operator, not to the construction accepting anything. -/
theorem merge_refuses_a_non_commuting_target :
    (mergeForLogical FormalRV.QEC.Algebraic.lpTiny [2, 4]).css_condition = false := by decide

/-- **THE COMPILED EXTRACTION CIRCUIT, WITH ITS RESOURCES.**  Independent counters on the syntax
tree: measurements, CNOTs, and physical width. -/
theorem lpTiny_merged_circuit_resources :
    measCountC (Round.ops (mergeRound FormalRV.QEC.Algebraic.lpTiny lpTinyTarget)) = 14
    ∧ cxCountC (Round.ops (mergeRound FormalRV.QEC.Algebraic.lpTiny lpTinyTarget)) = 41
    ∧ widthC (Round.ops (mergeRound FormalRV.QEC.Algebraic.lpTiny lpTinyTarget)) = 30 := by
  decide

/-- **THE COST OF THE DEFORMATION, VISIBLE AT THE CHECK LEVEL.**  Exactly ONE Z-check grows, and by
exactly one qubit: `[3,3,4,3,3,3]`.  Only checks that actually meet the target's support are
extended, and the growth is the length of the interval between their hits.  At `lpTiny` that
interval is 1; at `lpproc` a weight-66 target takes a weight-8 check to weight 70
(`.recycle_design/validate_lp_surgery_ancilla.py`).  This is the whole reason the construction is
correct-but-not-optimal, made checkable rather than asserted. -/
theorem lpTiny_merged_zcheck_weights :
    ((mergeForLogical FormalRV.QEC.Algebraic.lpTiny lpTinyTarget).hz.map (·.countP id))
      = [3, 3, 4, 3, 3, 3]
    ∧ (FormalRV.QEC.Algebraic.lpTiny.hz.map (·.countP id)) = [3, 3, 3, 3, 3, 3] := by decide

/-- And the circuit measures exactly the merged stabilizers - the forall-theorem, instantiated. -/
theorem lpTiny_merged_circuit_measures :
    Round.measuredDataObs
        ((mergeForLogical FormalRV.QEC.Algebraic.lpTiny lpTinyTarget).n
          + (mergeForLogical FormalRV.QEC.Algebraic.lpTiny lpTinyTarget).hx.length
          + (mergeForLogical FormalRV.QEC.Algebraic.lpTiny lpTinyTarget).hz.length)
        (mergeForLogical FormalRV.QEC.Algebraic.lpTiny lpTinyTarget).n
        (mergeRound FormalRV.QEC.Algebraic.lpTiny lpTinyTarget)
      = (mergeForLogical FormalRV.QEC.Algebraic.lpTiny lpTinyTarget).toStabilizers :=
  mergeRound_measures _ _ (by decide)

/-- **AND THE TARGET REALLY IS IN THE MERGED STABILIZER GROUP.**  The two chain checks multiply to
the logical operator on the data and cancel on the ancilla -- which is what makes measuring them
determine `X̄`.  The ancilla half of this is `ancRows_cancel`, forall-parameter; this instance pins
the data half, which needs the support to be duplicate-free. -/
theorem lpTiny_chain_product_is_the_target :
    vec_xor (chainRow 15 1 0 2) (chainRow 15 1 1 3)
      = padF 1 (FormalRV.QEC.Codes.LP.Basis.lp15LX.getD 0 []) := by decide

/-- **THE FULL CHAIN, AT THE REAL CODE, WITH ITS HYPOTHESES DISCHARGED.**  `mergeForLogical_css`
instantiated: `lpTiny` is well-shaped and CSS, the target commutes with every Z-check, therefore the
merged code is a CSS code -- now via the forall-theorem rather than a `decide` on the merged object. -/
theorem lpTiny_merged_css_via_the_forall_theorem :
    (mergeForLogical FormalRV.QEC.Algebraic.lpTiny lpTinyTarget).css_condition = true :=
  mergeForLogical_css _ _ (by decide) (by decide) (by decide)

/-! ### §5b. A TWO-MEASUREMENT PROGRAM, AND THE SIDE CONDITION BITING. -/

/-- Measure `X̄0` (support `[2,3]`) and then `Z̄1` (support `[0,7]`) — two logical measurements on
DIFFERENT logical qubits, so they commute and may both be merged in sequence. -/
def twoStepProgram : List MergeStep := [.xMeas [2, 3], .zMeas [0, 7]]

/-- **★★★★★ A TWO-MEASUREMENT PPM PROGRAM COMPILES, VIA THE FORALL-THEOREM.**  `ProgramOK` is
discharged at the real code, so `mergeProgram_css` is not vacuous here: there really is a program
satisfying its hypothesis, and the resulting object really is a CSS code. -/
theorem twoStep_compiles :
    ProgramOK FormalRV.QEC.Algebraic.lpTiny twoStepProgram
    ∧ (mergeProgram FormalRV.QEC.Algebraic.lpTiny twoStepProgram).css_condition = true
    ∧ (mergeProgram FormalRV.QEC.Algebraic.lpTiny twoStepProgram).n = 17 :=
  ⟨by decide,
   mergeProgram_css twoStepProgram _ (by decide) (by decide) (by decide),
   rfl⟩

/-- ⚠ **AND THE SIDE CONDITION REFUSES ANTICOMMUTING MEASUREMENTS.**  `Z̄0` has support `[2,6]`,
which meets the `X̄0` chain in one place — the two logicals ANTICOMMUTE, and you cannot merge both
without splitting in between.  `StepOK` says so.  This is what makes `§4c` a real constraint rather
than bookkeeping: the composition theorem's hypothesis is exactly the physics. -/
theorem anticommuting_second_measurement_is_refused :
    ¬ StepOK (stepCode FormalRV.QEC.Algebraic.lpTiny (.xMeas [2, 3])) (.zMeas [2, 6]) := by decide

/-- The compiled program's syndrome-extraction circuit, at the real code. -/
theorem twoStep_extraction_measures :
    Round.measuredDataObs
        ((mergeProgram FormalRV.QEC.Algebraic.lpTiny twoStepProgram).n
          + (mergeProgram FormalRV.QEC.Algebraic.lpTiny twoStepProgram).hx.length
          + (mergeProgram FormalRV.QEC.Algebraic.lpTiny twoStepProgram).hz.length)
        (mergeProgram FormalRV.QEC.Algebraic.lpTiny twoStepProgram).n
        (CSSCode.extractionRound (mergeProgram FormalRV.QEC.Algebraic.lpTiny twoStepProgram))
      = (mergeProgram FormalRV.QEC.Algebraic.lpTiny twoStepProgram).toStabilizers :=
  mergeProgram_extraction_measures _ _ (by decide)

/-- **★★★★★★ AN ADDRESSED PROGRAM COMPILES TO A CSS CODE.**

Give a `RingBasis` (address → ring-certified target) and a list of ADDRESSES; the compiled
deformation of the code is a CSS code.  Every hypothesis is either a field of the basis or a
cheap side condition, and none of them is a GF(2) computation. -/
theorem addressed_program_compiles {ℓ : Nat} {A : List (List Circ)} {rA nA : Nat}
    (B : RingBasis ℓ A rA nA) (addrs : List Nat)
    (hws : (liftedProduct ℓ A rA nA).well_shaped = true)
    (hcss : (liftedProduct ℓ A rA nA).css_condition = true)
    (hidx : ∀ i ∈ addrs, i < B.targets.length)
    (hbnd : ∀ i ∈ addrs, ∀ q ∈ ringSupport ℓ (B.target i), q < (liftedProduct ℓ A rA nA).n) :
    (mergeProgram (liftedProduct ℓ A rA nA) (addrs.map B.step)).css_condition = true := by
  have hmap : addrs.map B.step
      = (addrs.map (fun i => ringSupport ℓ (B.target i))).map (fun S => MergeStep.xMeas S) := by
    rw [List.map_map]; rfl
  rw [hmap]
  refine mergeProgram_css _ _ hws hcss (programOK_of_stepOK _ _ hws ?_ ?_)
  · intro S hS q hq
    rw [List.mem_map] at hS
    obtain ⟨i, hi, rfl⟩ := hS
    exact hbnd i hi q hq
  · intro S hS
    rw [List.mem_map] at hS
    obtain ⟨i, hi, rfl⟩ := hS
    exact B.stepOK i (hidx i hi)

/-! ## §6. Proof gate. -/

#verify_clean xorAll_append
#verify_clean xorAll_flatMap
#verify_clean xorAll_map_countP
#verify_clean xorAll_map_const_false
#verify_clean xorAll_map_eq_mem
#verify_clean liftrow_getD
#verify_clean hits_eq_ringHits
#verify_clean stepOK_of_ringCommutes
#verify_clean stepOK_preserved
#verify_clean RingBasis.stepOK
#verify_clean programOK_of_stepOK
#verify_clean addressed_program_compiles
#verify_clean ancRowG_length
#verify_clean solRow_length
#verify_clean par_ancRowG_solRow
#verify_clean mergeGraph_css
#verify_clean mergeForLogical_eq_mergeGraph
#verify_clean countP_xor_parity
#verify_clean circXor_contains
#verify_clean ringHitsAt_xor
#verify_clean ringCommutesB_xor
#verify_clean zeroRing_length
#verify_clean zeroRing_getElem
#verify_clean ringCommutesB_zero
#verify_clean ringXor_length
#verify_clean ringCommutesB_fold
#verify_clean RingFamily.at_len
#verify_clean RingFamily.at_cert
#verify_clean RingFamily.compile_cert
#verify_clean RingFamily.compile_length
#verify_clean zeroRing_targetOK
#verify_clean ringXor_targetOK
#verify_clean RingFamily.compile_targetOK


#verify_clean xAt_zero
#verify_clean xorAll_append_one
#verify_clean xAt_succ
#verify_clean chain_overlap_even
#verify_clean xAt_length
#verify_clean last_overlap_even
#verify_clean last_overlap_odd_when_target_does_not_commute
#verify_clean count_ancIn
#verify_clean ancilla_occurs_twice
#verify_clean ancilla_at_the_end_occurs_once
#verify_clean two_hit_pattern
#verify_clean two_hit_prefix_is_an_interval
#verify_clean indic_length
#verify_clean mergeForLogical_shape
#verify_clean mergeForLogical_well_shaped
#verify_clean mergeRound_measures
#verify_clean mergeRound_meas_count
#verify_clean mergeRound_measures_is_blind_to_the_target
#verify_clean dotBit_eq_par
#verify_clean par_append
#verify_clean par_replicate_false
#verify_clean par_indic
#verify_clean xorAll_cons
#verify_clean par_map_range
#verify_clean sel_two
#verify_clean par_ancRow_prefRow
#verify_clean hitsOf_getD
#verify_clean mergeForLogical_css
#verify_clean xorAll_eq_count_parity
#verify_clean ancRows_cancel
#verify_clean ancRows_do_not_cancel_past_the_end
#verify_clean lpTiny_chain_product_is_the_target
#verify_clean lpTiny_merged_css_via_the_forall_theorem
#verify_clean par_comm
#verify_clean dotBit_comm
#verify_clean orthogonal_iff
#verify_clean orthogonal_comm
#verify_clean swapSectors_css
#verify_clean swapSectors_well_shaped
#verify_clean mergeForLogicalZ_well_shaped
#verify_clean mergeForLogicalZ_css
#verify_clean stepCode_well_shaped
#verify_clean stepCode_css
#verify_clean mergeProgram_well_shaped
#verify_clean mergeProgram_css
#verify_clean mergeProgram_extraction_measures
#verify_clean twoStep_compiles
#verify_clean anticommuting_second_measurement_is_refused
#verify_clean twoStep_extraction_measures
#verify_clean lpTiny_merged_is_a_css_code
#verify_clean merge_refuses_a_non_commuting_target
#verify_clean lpTiny_merged_circuit_resources
#verify_clean lpTiny_merged_zcheck_weights
#verify_clean lpTiny_merged_circuit_measures

end FormalRV.QEC.Surgery
