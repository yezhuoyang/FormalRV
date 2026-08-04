/-
  FormalRV.Descent.AngleDepth
  ───────────────────────────
  **M3 — THE DEPTH-PARAMETRIC ANGLE IR.**

  The Pauli-rotation IR's angle type (`PauliRotation/Syntax.lean:44`) is a FOUR-CONSTRUCTOR
  ENUM

      inductive RAngle where | pi | piHalf | piQuarter | piEighth

  with floor `π/8`.  `Descent/Prims.lean:811` proves the exact consequence

      RAngle_representable_iff (e) : (∃ α : RAngle, α.val = π / 2 ^ e) ↔ e ≤ 3

  so the ideal inverse QFT — whose ladder rung at distance `d` needs `π / 2 ^ (d+2)`
  (`Prims.lean:835-842`) — leaves the language from `d = 2` on.  That fixed enum is the one
  NON-PARAMETRIC wart in the descent stack: every other tier (`Circ`, `Gate`, `PPMSym`,
  `PPMProg`) is parametric in its widths and its programs, but the angle alphabet is frozen.

  This module makes ANGLE DEPTH A PARAMETER, per the project's standing layered-parametric-syntax
  directive, WITHOUT touching `RAngle`:

    §1  `RAngleN` — the depth-parametric angle `π / 2 ^ exp`, `exp : Nat`, with `RAngleN.val`.
    §2  The embedding `ofRAngle : RAngle → RAngleN` (value-preserving) and the partial inverse
        `toRAngle? : RAngleN → Option RAngle`, together with
        `RAngleN_representable_iff : (∃ a : RAngle, a.val = r.val) ↔ r.exp ≤ 3`
        — i.e. **the existing IR is EXACTLY the depth-3 truncation of this one**.
    §3  `RotN` — rotations over the extended alphabet, with the same `neg`/`axis` shape as `Rot`,
        and the down-conversion `RotN.toRot?` / `toRots?` / `toRotProg?`.
    §4  `magicDepth` — the maximum angle exponent of a list (resp. layer, program) of extended
        rotations — and the theorem that **`magicDepth ≤ 3` iff the program is expressible in the
        EXISTING `RAngle` IR**, constructively (the down-conversion succeeds), value-preservingly
        (`Rot.theta` is preserved) and axis-preservingly.
    §5  The QFT rungs: every rung IS expressible in `RAngleN` (trivially, by construction), while
        `Prims`' obstruction says no `RAngle` denotes it for `d ≥ 2`.  That asymmetry — expressible
        upstairs, provably not downstairs — is the whole point of the module.
    §6  Non-vacuity: concrete `#guard`s and a `decide`-backed joint witness, with a NEGATIVE
        CONTROL at the adjacent depth (depth 3 converts, depth 4 does not).

  ## ⚠ HONEST SCOPE — read before citing anything here

  * **`RAngleN` with `exp > 3` is NOT directly fault-tolerantly realizable.**  Nothing in this
    module lowers an extended rotation to a `PPMProg`.  The repo's lowering
    (`PauliRotation/Compiler/ToPPM/Lowering.lean:91 lowerRot`) is a TOTAL function over the four
    `RAngle` constructors and has no arm for depth ≥ 4 — by design, because `useT`/`useCCZ` is the
    entire non-Clifford budget of `PPMStmt` (`PPM/Syntax/Program.lean:66`).  Realizing an
    `exp > 3` rotation on a fault-tolerant substrate requires a Clifford+T SYNTHESIS obligation,
    which this repo deliberately does NOT axiomatize; it must be carried as a NAMED CONTRACT in
    the `CliffordTToPPMProgContract` style (`PPM/Gadgets/QFT/AQFTCliffordTBoundary.lean:60`).
    That is milestone M4 and it is NOT delivered here.
  * **No semantics.**  This module gives `RAngleN.val`/`RotN.theta` (real numbers) only.  It does
    NOT give `RotN` a matrix denotation, does NOT prove any `uc_eval`/`seqDenote` identity, and
    does NOT connect to `Descent/LayerWeld.lean`'s operator-norm bounds.  The rotation ALGEBRA
    (`rotOf_mul_same` / `rotOf_cancel` / `rotOf_comm`, `Semantics/Core.lean:78,91,97`) is already
    stated over an ARBITRARY real `θ`, so a future `RotN` denotation inherits it for free — but
    that inheritance is asserted as a plan, not proved here.
  * **`magicDepth` is a SYNTACTIC maximum, not a cost.**  It is deliberately NOT a T-count.
    `Resource/RotationCount.lean:46 countPi8` IS the T-count precisely because `RAngle` is a
    finite enum; that identity does not survive to `RAngleN` and this module does not claim it.
  * **The negative half is about a SINGLE angle**, inherited verbatim from `Prims`' own honest
    scope (`Prims.lean:33-38`): `rungAngle_not_RAngle` says no ONE `RAngle` denotes `π/2^(d+2)`
    for `d ≥ 2`.  It does NOT rule out a SEQUENCE of `RAngle` rotations realizing that rung.  Do
    not cite it as a full impossibility result.
  * **This module is not in `FormalRV.lean`.**  It is a leaf that no other module imports yet; the
    author of this file was scoped to exactly one file and must not edit the build root.

  Everything in §2/§5's negative direction is REUSED from `Descent/Prims.lean` §3 — nothing about
  the four-angle obstruction is reproved here.
-/
import FormalRV.Descent.Prims
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.AngleDepth

open FormalRV.PauliRotation
open FormalRV.PPM.Prog

/-! ## §1. The depth-parametric angle. -/

/-- **The depth-parametric rotation angle** `π / 2 ^ exp`.  A one-field structure over `Nat`
rather than an enum: the angle alphabet becomes a PARAMETER of the IR instead of a fixed
four-element type.  `exp = 0,1,2,3` are exactly the existing `pi, piHalf, piQuarter, piEighth`
(§2); `exp ≥ 4` is the extension the exact QFT needs and the T-only PPM target lacks. -/
structure RAngleN where
  exp : Nat
  deriving Repr, DecidableEq

/-- The real value of a depth-parametric angle, in the same full-angle Litinski convention as
`RAngle.val` (`PauliRotation/Semantics/Core.lean:33`). -/
noncomputable def RAngleN.val (r : RAngleN) : ℝ := Real.pi / 2 ^ r.exp

theorem RAngleN.val_def (r : RAngleN) : r.val = Real.pi / 2 ^ r.exp := rfl

theorem RAngleN.val_pos (r : RAngleN) : 0 < r.val := by
  have hpi := Real.pi_pos
  have h2 : (0 : ℝ) < 2 ^ r.exp := by positivity
  exact div_pos hpi h2

/-! ## §2. `RAngle` is EXACTLY the depth-3 truncation. -/

/-- The embedding of the existing four-constructor alphabet. -/
def ofRAngle : RAngle → RAngleN
  | .pi        => ⟨0⟩
  | .piHalf    => ⟨1⟩
  | .piQuarter => ⟨2⟩
  | .piEighth  => ⟨3⟩

/-- **The embedding is value-preserving** — `RAngleN` genuinely extends `RAngle`, it does not
merely index it. -/
theorem ofRAngle_val (a : RAngle) : (ofRAngle a).val = a.val := by
  cases a <;> norm_num [ofRAngle, RAngleN.val, RAngle.val]

theorem ofRAngle_exp_le_three (a : RAngle) : (ofRAngle a).exp ≤ 3 := by
  cases a <;> decide

theorem ofRAngle_injective {a b : RAngle} (h : ofRAngle a = ofRAngle b) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; exact absurd h (by decide))

/-- The partial inverse: an extended angle comes back into the existing IR iff its depth is
at most 3. -/
def toRAngle? (r : RAngleN) : Option RAngle :=
  match r.exp with
  | 0 => some .pi
  | 1 => some .piHalf
  | 2 => some .piQuarter
  | 3 => some .piEighth
  | _ => none

theorem toRAngle?_isSome_iff (r : RAngleN) :
    (toRAngle? r).isSome = true ↔ r.exp ≤ 3 := by
  obtain ⟨e⟩ := r
  match e with
  | 0 => simp [toRAngle?]
  | 1 => simp [toRAngle?]
  | 2 => simp [toRAngle?]
  | 3 => simp [toRAngle?]
  | (n + 4) => simp [toRAngle?]

theorem toRAngle?_ofRAngle (a : RAngle) : toRAngle? (ofRAngle a) = some a := by
  cases a <;> rfl

/-- The partial inverse is value-preserving too, so the round trip is exact on both sides. -/
theorem toRAngle?_val {r : RAngleN} {a : RAngle} (h : toRAngle? r = some a) : a.val = r.val := by
  obtain ⟨e⟩ := r
  match e with
  | 0 => simp [toRAngle?] at h; subst h; norm_num [RAngleN.val, RAngle.val]
  | 1 => simp [toRAngle?] at h; subst h; norm_num [RAngleN.val, RAngle.val]
  | 2 => simp [toRAngle?] at h; subst h; norm_num [RAngleN.val, RAngle.val]
  | 3 => simp [toRAngle?] at h; subst h; norm_num [RAngleN.val, RAngle.val]
  | (n + 4) => simp [toRAngle?] at h

/-- **★★ THE TRUNCATION THEOREM.**  A depth-parametric angle is denotable by the EXISTING
four-constructor IR **iff its depth is at most 3**.  This is `Prims.RAngle_representable_iff`
(`Descent/Prims.lean:811`) read at the new type; the obstruction is REUSED, not reproved. -/
theorem RAngleN_representable_iff (r : RAngleN) :
    (∃ a : RAngle, a.val = r.val) ↔ r.exp ≤ 3 := by
  simpa [RAngleN.val] using FormalRV.Descent.Prims.RAngle_representable_iff r.exp

/-- The negative form, for the record. -/
theorem RAngleN_not_representable {r : RAngleN} (h : 4 ≤ r.exp) (a : RAngle) : a.val ≠ r.val := by
  intro hv
  have := (RAngleN_representable_iff r).mp ⟨a, hv⟩
  omega

/-- **The extension is STRICT** — a concrete witness, so "`RAngleN` extends `RAngle`" is not a
docstring claim.  (Non-degeneracy: `⟨4⟩.val = π/16 > 0`.) -/
theorem exists_RAngleN_not_RAngle : ∃ r : RAngleN, (0 < r.val) ∧ ∀ a : RAngle, a.val ≠ r.val :=
  ⟨⟨4⟩, RAngleN.val_pos _, fun a => RAngleN_not_representable (by decide) a⟩

/-! ## §3. Rotations over the extended alphabet.

`RotN` mirrors `Rot` (`PauliRotation/Syntax.lean:59`) field for field, changing only the angle
type.  `Rot.wf` and `Rot.width` never inspect the angle (`Syntax.lean:97,115`), so the
well-formedness and width readouts transfer unchanged — proved in §4. -/

/-- An extended Pauli-product rotation `e^{∓i·θ·axis}` with `θ = π / 2 ^ angle.exp`. -/
structure RotN where
  neg   : Bool
  angle : RAngleN
  axis  : PauliProduct
  deriving Repr, DecidableEq

/-- A parallel layer of extended rotations. -/
abbrev RotNLayer := List RotN

/-- An extended rotation program: a sequence of parallel layers. -/
abbrev RotNProg := List RotNLayer

/-- The signed real angle — the exact analogue of `Rot.theta` (`Semantics/Core.lean:40`). -/
noncomputable def RotN.theta (r : RotN) : ℝ :=
  if r.neg then -r.angle.val else r.angle.val

/-- Well-formedness, verbatim from `Rot.wf` (`Syntax.lean:97`) — angle-blind. -/
def RotN.wf (r : RotN) : Bool := sortedStrict r.axis && !r.axis.isEmpty

/-- Quantum width, verbatim from `Rot.width` (`Syntax.lean:115`) — angle-blind. -/
def RotN.width (r : RotN) : Nat := r.axis.width

/-- The embedding of an existing rotation. -/
def ofRot (r : Rot) : RotN := ⟨r.neg, ofRAngle r.angle, r.axis⟩

theorem ofRot_theta (r : Rot) : (ofRot r).theta = r.theta := by
  unfold RotN.theta Rot.theta ofRot
  simp [ofRAngle_val]

theorem ofRot_axis (r : Rot) : (ofRot r).axis = r.axis := rfl

theorem ofRot_wf (r : Rot) : (ofRot r).wf = r.wf := rfl

theorem ofRot_width (r : Rot) : (ofRot r).width = r.width := rfl

/-- Down-conversion of one extended rotation into the existing IR. -/
def RotN.toRot? (r : RotN) : Option Rot :=
  (toRAngle? r.angle).map (fun a => ⟨r.neg, a, r.axis⟩)

theorem RotN.toRot?_isSome_iff (r : RotN) : r.toRot?.isSome = true ↔ r.angle.exp ≤ 3 := by
  simp [RotN.toRot?, ← toRAngle?_isSome_iff]

theorem RotN.toRot?_ofRot (r : Rot) : (ofRot r).toRot? = some r := by
  cases r with
  | mk neg angle axis => cases angle <;> rfl

theorem RotN.toRot?_theta {r : RotN} {r' : Rot} (h : r.toRot? = some r') : r'.theta = r.theta := by
  unfold RotN.toRot? at h
  cases ha : toRAngle? r.angle with
  | none => rw [ha] at h; simp at h
  | some a =>
      rw [ha] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hv := toRAngle?_val ha
      subst h
      unfold Rot.theta RotN.theta
      simp [hv]

theorem RotN.toRot?_axis {r : RotN} {r' : Rot} (h : r.toRot? = some r') : r'.axis = r.axis := by
  unfold RotN.toRot? at h
  cases ha : toRAngle? r.angle with
  | none => rw [ha] at h; simp at h
  | some a =>
      rw [ha] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h; rfl

theorem RotN.toRot?_neg {r : RotN} {r' : Rot} (h : r.toRot? = some r') : r'.neg = r.neg := by
  unfold RotN.toRot? at h
  cases ha : toRAngle? r.angle with
  | none => rw [ha] at h; simp at h
  | some a =>
      rw [ha] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h; rfl

theorem RotN.toRot?_wf {r : RotN} {r' : Rot} (h : r.toRot? = some r') : r'.wf = r.wf := by
  unfold Rot.wf RotN.wf
  rw [RotN.toRot?_axis h]

theorem RotN.toRot?_width {r : RotN} {r' : Rot} (h : r.toRot? = some r') :
    r'.width = r.width := by
  unfold Rot.width RotN.width
  rw [RotN.toRot?_axis h]

/-! ## §4. `magicDepth` and the expressibility theorem.

`magicDepth` is the MAXIMUM angle exponent occurring in a list / layer / program of extended
rotations.  It is a purely syntactic walk in the style of `Resource/RotationCount.lean`, and it is
NOT a cost model — see the header's honest scope. -/

/-- The maximum exponent over a list of extended ANGLES. -/
def magicDepthA : List RAngleN → Nat
  | []     => 0
  | r :: t => max r.exp (magicDepthA t)

/-- **The magic depth of a list of extended rotations**: the largest `e` with a `π/2^e` factor. -/
def magicDepth : List RotN → Nat
  | []     => 0
  | r :: t => max r.angle.exp (magicDepth t)

/-- The magic depth of a whole layered program. -/
def magicDepthProg : RotNProg → Nat
  | []     => 0
  | L :: p => max (magicDepth L) (magicDepthProg p)

theorem magicDepth_eq_magicDepthA (rs : List RotN) :
    magicDepth rs = magicDepthA (rs.map RotN.angle) := by
  induction rs with
  | nil => rfl
  | cons r t ih =>
      show max r.angle.exp (magicDepth t) = max r.angle.exp (magicDepthA (t.map RotN.angle))
      rw [ih]

theorem magicDepthA_le_iff (rs : List RAngleN) (e : Nat) :
    magicDepthA rs ≤ e ↔ ∀ r ∈ rs, r.exp ≤ e := by
  induction rs with
  | nil => simp [magicDepthA]
  | cons r t ih =>
      show max r.exp (magicDepthA t) ≤ e ↔ _
      simp only [max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem le_magicDepthA_of_mem {r : RAngleN} {rs : List RAngleN} (h : r ∈ rs) :
    r.exp ≤ magicDepthA rs :=
  (magicDepthA_le_iff rs (magicDepthA rs)).mp le_rfl r h

theorem magicDepth_le_iff (rs : List RotN) (e : Nat) :
    magicDepth rs ≤ e ↔ ∀ r ∈ rs, r.angle.exp ≤ e := by
  induction rs with
  | nil => simp [magicDepth]
  | cons r t ih =>
      show max r.angle.exp (magicDepth t) ≤ e ↔ _
      simp only [max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem le_magicDepth_of_mem {r : RotN} {rs : List RotN} (h : r ∈ rs) :
    r.angle.exp ≤ magicDepth rs :=
  (magicDepth_le_iff rs (magicDepth rs)).mp le_rfl r h

theorem magicDepthA_append (rs ss : List RAngleN) :
    magicDepthA (rs ++ ss) = max (magicDepthA rs) (magicDepthA ss) := by
  induction rs with
  | nil => simp [magicDepthA]
  | cons r t ih =>
      show max r.exp (magicDepthA (t ++ ss)) = _
      rw [ih]
      show max r.exp (max (magicDepthA t) (magicDepthA ss))
          = max (max r.exp (magicDepthA t)) (magicDepthA ss)
      omega

theorem magicDepth_append (rs ss : List RotN) :
    magicDepth (rs ++ ss) = max (magicDepth rs) (magicDepth ss) := by
  induction rs with
  | nil => simp [magicDepth]
  | cons r t ih =>
      show max r.angle.exp (magicDepth (t ++ ss)) = _
      rw [ih]
      show max r.angle.exp (max (magicDepth t) (magicDepth ss))
          = max (max r.angle.exp (magicDepth t)) (magicDepth ss)
      omega

theorem magicDepthProg_append (p q : RotNProg) :
    magicDepthProg (p ++ q) = max (magicDepthProg p) (magicDepthProg q) := by
  induction p with
  | nil => simp [magicDepthProg]
  | cons L t ih =>
      show max (magicDepth L) (magicDepthProg (t ++ q)) = _
      rw [ih]
      show max (magicDepth L) (max (magicDepthProg t) (magicDepthProg q))
          = max (max (magicDepth L) (magicDepthProg t)) (magicDepthProg q)
      omega

theorem magicDepthProg_le_iff (p : RotNProg) (e : Nat) :
    magicDepthProg p ≤ e ↔ ∀ L ∈ p, magicDepth L ≤ e := by
  induction p with
  | nil => simp [magicDepthProg]
  | cons L t ih =>
      show max (magicDepth L) (magicDepthProg t) ≤ e ↔ _
      simp only [max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- **The existing IR sits at depth ≤ 3** — the embedding never produces an extended angle. -/
theorem magicDepth_ofRot_map (rs : List Rot) : magicDepth (rs.map ofRot) ≤ 3 := by
  rw [magicDepth_le_iff]
  intro r hr
  obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
  exact ofRAngle_exp_le_three r₀.angle

/-- Down-conversion of a list of extended rotations. -/
def toRots? : List RotN → Option (List Rot)
  | []     => some []
  | r :: t =>
      match r.toRot?, toRots? t with
      | some r', some t' => some (r' :: t')
      | _, _ => none

/-- Down-conversion of a whole layered program. -/
def toRotProg? : RotNProg → Option RotProg
  | []     => some []
  | L :: p =>
      match toRots? L, toRotProg? p with
      | some L', some p' => some (L' :: p')
      | _, _ => none

/-- **★★★ THE EXPRESSIBILITY THEOREM (list level).**  A list of extended rotations converts into
the EXISTING four-angle IR **iff its magic depth is at most 3**.  Both directions: `≤ 3` gives an
actual `List Rot`, `≥ 4` gives `none`. -/
theorem toRots?_isSome_iff (rs : List RotN) :
    (toRots? rs).isSome = true ↔ magicDepth rs ≤ 3 := by
  induction rs with
  | nil => simp [toRots?, magicDepth]
  | cons r t ih =>
      show ((match r.toRot?, toRots? t with
              | some r', some t' => some (r' :: t')
              | _, _ => none) : Option (List Rot)).isSome = true
            ↔ max r.angle.exp (magicDepth t) ≤ 3
      rw [max_le_iff, ← RotN.toRot?_isSome_iff, ← ih]
      cases hr : r.toRot? <;> cases ht : toRots? t <;> simp

/-- **★★★ THE EXPRESSIBILITY THEOREM (program level).** -/
theorem toRotProg?_isSome_iff (p : RotNProg) :
    (toRotProg? p).isSome = true ↔ magicDepthProg p ≤ 3 := by
  induction p with
  | nil => simp [toRotProg?, magicDepthProg]
  | cons L t ih =>
      show ((match toRots? L, toRotProg? t with
              | some L', some p' => some (L' :: p')
              | _, _ => none) : Option RotProg).isSome = true
            ↔ max (magicDepth L) (magicDepthProg t) ≤ 3
      rw [max_le_iff, ← toRots?_isSome_iff, ← ih]
      cases hL : toRots? L <;> cases ht : toRotProg? t <;> simp

/-- The embedding round-trips at the list level. -/
theorem toRots?_ofRots (rs : List Rot) : toRots? (rs.map ofRot) = some rs := by
  induction rs with
  | nil => rfl
  | cons r t ih =>
      show (match (ofRot r).toRot?, toRots? (t.map ofRot) with
              | some r', some t' => some (r' :: t')
              | _, _ => none) = _
      rw [RotN.toRot?_ofRot, ih]

/-- The embedding round-trips at the program level. -/
theorem toRotProg?_ofRotProg (p : RotProg) :
    toRotProg? (p.map (List.map ofRot)) = some p := by
  induction p with
  | nil => rfl
  | cons L t ih =>
      show (match toRots? (L.map ofRot), toRotProg? (t.map (List.map ofRot)) with
              | some L', some p' => some (L' :: p')
              | _, _ => none) = _
      rw [toRots?_ofRots, ih]

/-- **Down-conversion is value-preserving**: the recovered `Rot` list has exactly the same signed
angles.  So "expressible at depth ≤ 3" is expressibility of the SAME rotations, not of some
approximation. -/
theorem toRots?_theta {rs : List RotN} {out : List Rot} (h : toRots? rs = some out) :
    out.map Rot.theta = rs.map RotN.theta := by
  induction rs generalizing out with
  | nil => cases h; rfl
  | cons r t ih =>
      revert h
      show (match r.toRot?, toRots? t with
              | some r', some t' => some (r' :: t')
              | _, _ => none) = some out → _
      cases hr : r.toRot? with
      | none => intro h; simp at h
      | some r' =>
        cases ht : toRots? t with
        | none => intro h; simp at h
        | some t' =>
          intro h
          simp only [Option.some.injEq] at h
          cases h
          simp only [List.map_cons, RotN.toRot?_theta hr, ih ht]

/-- Down-conversion is axis-preserving, hence preserves every angle-blind readout
(`Rot.wf`, `Rot.width`, `commF`, `layerComm`). -/
theorem toRots?_axis {rs : List RotN} {out : List Rot} (h : toRots? rs = some out) :
    out.map Rot.axis = rs.map RotN.axis := by
  induction rs generalizing out with
  | nil => cases h; rfl
  | cons r t ih =>
      revert h
      show (match r.toRot?, toRots? t with
              | some r', some t' => some (r' :: t')
              | _, _ => none) = some out → _
      cases hr : r.toRot? with
      | none => intro h; simp at h
      | some r' =>
        cases ht : toRots? t with
        | none => intro h; simp at h
        | some t' =>
          intro h
          simp only [Option.some.injEq] at h
          cases h
          simp only [List.map_cons, RotN.toRot?_axis hr, ih ht]

/-! ## §5. The QFT rungs — expressible upstairs, provably not downstairs.

`Prims.lean:835-842` fixes the convention: an inverse-QFT ladder rung at distance `d` needs the
discrete angle `π / 2 ^ (d+2)`. -/

/-- **The inverse-QFT ladder rung at distance `d`**, as a depth-parametric angle. -/
def rungAngle (d : Nat) : RAngleN := ⟨d + 2⟩

theorem rungAngle_val (d : Nat) : (rungAngle d).val = Real.pi / 2 ^ (d + 2) := rfl

theorem rungAngle_exp (d : Nat) : (rungAngle d).exp = d + 2 := rfl

/-- **★★★ EVERY RUNG IS EXPRESSIBLE IN `RAngleN`** — at every distance, with no error term and no
synthesis obligation at the SYNTAX level.  This is trivial by construction, and that triviality is
exactly the deliverable: the depth-parametric IR can NAME the exact QFT, whereas
`Prims.QFTinv_rung_not_representable` says the four-angle IR cannot from `d = 2` on. -/
theorem rungAngle_expressible (d : Nat) : ∃ r : RAngleN, r.val = Real.pi / 2 ^ (d + 2) :=
  ⟨rungAngle d, rfl⟩

/-- The four-angle side of the same rung, REUSED from `Prims.QFTinv_rung_representable_iff`
(`Descent/Prims.lean:855`). -/
theorem rungAngle_RAngle_representable_iff (d : Nat) :
    (∃ a : RAngle, a.val = (rungAngle d).val) ↔ d ≤ 1 := by
  simpa [rungAngle_val] using FormalRV.Descent.Prims.QFTinv_rung_representable_iff d

/-- The negative form, REUSED from `Prims.QFTinv_rung_not_representable` (`Prims.lean:860`).
⚠ SINGLE-angle statement — see the header's honest scope. -/
theorem rungAngle_not_RAngle (d : Nat) (hd : 2 ≤ d) (a : RAngle) : a.val ≠ (rungAngle d).val := by
  rw [rungAngle_val]
  exact FormalRV.Descent.Prims.QFTinv_rung_not_representable d hd a

/-- The rung angles of an EXACT `m`-wire inverse QFT: one per distance `d ∈ {1, …, m−1}`. -/
def iqftRungAngles (m : Nat) : List RAngleN := (List.range' 1 (m - 1)).map rungAngle

theorem iqftRungAngles_all_rungs (m : Nat) :
    ∀ r ∈ iqftRungAngles m, ∃ d, r = rungAngle d := by
  intro r hr
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
  exact ⟨d, rfl⟩

theorem rungAngle_mem_iqftRungAngles {m d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ m - 1) :
    rungAngle d ∈ iqftRungAngles m :=
  List.mem_map.mpr ⟨d, List.mem_range'_1.mpr ⟨h1, by omega⟩, rfl⟩

/-- The exact `m`-wire inverse QFT reaches magic depth at least `m + 1`. -/
theorem iqftRungAngles_magicDepth_ge (m : Nat) (hm : 2 ≤ m) :
    m + 1 ≤ magicDepthA (iqftRungAngles m) := by
  have hmem : rungAngle (m - 1) ∈ iqftRungAngles m :=
    rungAngle_mem_iqftRungAngles (by omega) le_rfl
  have h := le_magicDepthA_of_mem hmem
  have he : (rungAngle (m - 1)).exp = (m - 1) + 2 := rfl
  omega

/-- **★★ THE ASYMMETRY, IN ONE STATEMENT.**  For `m ≥ 3` the exact `m`-wire inverse QFT is
* NAMEABLE in the depth-parametric IR at every rung, exactly, with no error term; and
* OUT of the depth-3 truncation, hence not expressible in the existing four-angle `RAngle` IR.

Making the depth a PARAMETER is therefore necessary and sufficient to state the exact QFT at this
tier.  ⚠ This says nothing about FAULT-TOLERANT realizability of the extended angles — that is the
M4 synthesis contract, not delivered here. -/
theorem exact_iqft_expressible_but_not_at_depth_three (m : Nat) (hm : 3 ≤ m) :
    (∀ d, ∃ r : RAngleN, r.val = Real.pi / 2 ^ (d + 2)) ∧
      ¬ (magicDepthA (iqftRungAngles m) ≤ 3) := by
  refine ⟨rungAngle_expressible, ?_⟩
  have := iqftRungAngles_magicDepth_ge m (by omega)
  omega

/-! ## §6. Non-vacuity — concrete witnesses with an adjacent-band NEGATIVE CONTROL.

Per the repo's guard discipline: a band assertion is worthless without the negative control on the
adjacent band.  `demoLow` sits at depth 3 (the last expressible rung) and `demoHigh` at depth 4
(the first inexpressible one); both are asserted. -/

/-- Depth 3 — a `T`-level rotation, the deepest angle the existing IR has. -/
def demoLow : List RotN := [⟨false, ⟨3⟩, [⟨0, PKind.z⟩]⟩]

/-- Depth 4 — `π/16`, the first angle the existing IR does NOT have. -/
def demoHigh : List RotN := [⟨false, ⟨4⟩, [⟨0, PKind.z⟩]⟩]

#guard magicDepth demoLow == 3
#guard magicDepth demoHigh == 4
#guard (toRots? demoLow).isSome == true
#guard (toRots? demoHigh).isSome == false
#guard toRots? demoLow == some [(⟨false, RAngle.piEighth, [⟨0, PKind.z⟩]⟩ : Rot)]
#guard toRAngle? ⟨3⟩ == some RAngle.piEighth
#guard toRAngle? ⟨4⟩ == none
#guard iqftRungAngles 3 == [⟨3⟩, ⟨4⟩]
#guard iqftRungAngles 2 == [⟨3⟩]
#guard magicDepthA (iqftRungAngles 5) == 6
#guard magicDepthA (iqftRungAngles 2) == 3
#guard toRots? (([⟨false, RAngle.piQuarter, [⟨1, PKind.x⟩]⟩] : List Rot).map ofRot)
        == some [(⟨false, RAngle.piQuarter, [⟨1, PKind.x⟩]⟩ : Rot)]

/-- **JOINT NON-DEGENERATE WITNESS**, kernel-decided: the boundary is exercised on BOTH sides at
adjacent depths, with the well-formedness readout non-trivial on each. -/
theorem angleDepth_boundary_witness :
    magicDepth demoLow = 3 ∧ (toRots? demoLow).isSome = true ∧
    magicDepth demoHigh = 4 ∧ (toRots? demoHigh).isSome = false ∧
    (demoLow.all RotN.wf) = true ∧ (demoHigh.all RotN.wf) = true := by
  decide

/-- The same boundary at the REAL-VALUED level, so the witness is not merely syntactic:
`π/8` is an `RAngle`, `π/16` is not, and both are strictly positive. -/
theorem angleDepth_boundary_witness_val :
    (∃ a : RAngle, a.val = (⟨3⟩ : RAngleN).val) ∧
    (∀ a : RAngle, a.val ≠ (⟨4⟩ : RAngleN).val) ∧
    0 < (⟨4⟩ : RAngleN).val := by
  refine ⟨(RAngleN_representable_iff ⟨3⟩).mpr (by decide), ?_, RAngleN.val_pos _⟩
  exact fun a => RAngleN_not_representable (by decide) a

/-! ## §7. Axiom-cleanliness gates. -/

#verify_clean FormalRV.Descent.AngleDepth.RAngleN.val_def
#verify_clean FormalRV.Descent.AngleDepth.RAngleN.val_pos
#verify_clean FormalRV.Descent.AngleDepth.ofRAngle_val
#verify_clean FormalRV.Descent.AngleDepth.ofRAngle_exp_le_three
#verify_clean FormalRV.Descent.AngleDepth.ofRAngle_injective
#verify_clean FormalRV.Descent.AngleDepth.toRAngle?_isSome_iff
#verify_clean FormalRV.Descent.AngleDepth.toRAngle?_ofRAngle
#verify_clean FormalRV.Descent.AngleDepth.toRAngle?_val
#verify_clean FormalRV.Descent.AngleDepth.RAngleN_representable_iff
#verify_clean FormalRV.Descent.AngleDepth.RAngleN_not_representable
#verify_clean FormalRV.Descent.AngleDepth.exists_RAngleN_not_RAngle
#verify_clean FormalRV.Descent.AngleDepth.ofRot_theta
#verify_clean FormalRV.Descent.AngleDepth.ofRot_axis
#verify_clean FormalRV.Descent.AngleDepth.ofRot_wf
#verify_clean FormalRV.Descent.AngleDepth.ofRot_width
#verify_clean FormalRV.Descent.AngleDepth.RotN.toRot?_isSome_iff
#verify_clean FormalRV.Descent.AngleDepth.RotN.toRot?_ofRot
#verify_clean FormalRV.Descent.AngleDepth.RotN.toRot?_theta
#verify_clean FormalRV.Descent.AngleDepth.RotN.toRot?_axis
#verify_clean FormalRV.Descent.AngleDepth.RotN.toRot?_neg
#verify_clean FormalRV.Descent.AngleDepth.RotN.toRot?_wf
#verify_clean FormalRV.Descent.AngleDepth.RotN.toRot?_width
#verify_clean FormalRV.Descent.AngleDepth.magicDepth_eq_magicDepthA
#verify_clean FormalRV.Descent.AngleDepth.magicDepthA_le_iff
#verify_clean FormalRV.Descent.AngleDepth.le_magicDepthA_of_mem
#verify_clean FormalRV.Descent.AngleDepth.magicDepth_le_iff
#verify_clean FormalRV.Descent.AngleDepth.le_magicDepth_of_mem
#verify_clean FormalRV.Descent.AngleDepth.magicDepthA_append
#verify_clean FormalRV.Descent.AngleDepth.magicDepth_append
#verify_clean FormalRV.Descent.AngleDepth.magicDepthProg_append
#verify_clean FormalRV.Descent.AngleDepth.magicDepthProg_le_iff
#verify_clean FormalRV.Descent.AngleDepth.magicDepth_ofRot_map
#verify_clean FormalRV.Descent.AngleDepth.toRots?_isSome_iff
#verify_clean FormalRV.Descent.AngleDepth.toRotProg?_isSome_iff
#verify_clean FormalRV.Descent.AngleDepth.toRots?_ofRots
#verify_clean FormalRV.Descent.AngleDepth.toRotProg?_ofRotProg
#verify_clean FormalRV.Descent.AngleDepth.toRots?_theta
#verify_clean FormalRV.Descent.AngleDepth.toRots?_axis
#verify_clean FormalRV.Descent.AngleDepth.rungAngle_val
#verify_clean FormalRV.Descent.AngleDepth.rungAngle_exp
#verify_clean FormalRV.Descent.AngleDepth.rungAngle_expressible
#verify_clean FormalRV.Descent.AngleDepth.rungAngle_RAngle_representable_iff
#verify_clean FormalRV.Descent.AngleDepth.rungAngle_not_RAngle
#verify_clean FormalRV.Descent.AngleDepth.iqftRungAngles_all_rungs
#verify_clean FormalRV.Descent.AngleDepth.rungAngle_mem_iqftRungAngles
#verify_clean FormalRV.Descent.AngleDepth.iqftRungAngles_magicDepth_ge
#verify_clean FormalRV.Descent.AngleDepth.exact_iqft_expressible_but_not_at_depth_three
#verify_clean FormalRV.Descent.AngleDepth.angleDepth_boundary_witness
#verify_clean FormalRV.Descent.AngleDepth.angleDepth_boundary_witness_val

end FormalRV.Descent.AngleDepth
