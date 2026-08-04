/-
  FormalRV.Descent.RotN
  ─────────────────────
  **THE DEPTH-PARAMETRIC ROTATION IR, WITH ITS MATRIX SEMANTICS.**

  `Descent/AngleDepth.lean` (M3) made the angle alphabet a PARAMETER — `RAngleN.exp : Nat`,
  `RAngleN.val = π / 2 ^ exp` — and gave the extended rotation record

      structure RotN where neg : Bool ; angle : RAngleN ; axis : PauliProduct   (AngleDepth.lean:177)

  but it deliberately stopped at REAL NUMBERS: its own honest scope says
  "**No semantics.**  This module … does NOT give `RotN` a matrix denotation"
  (`AngleDepth.lean:53-56`).  This module supplies exactly that missing half, and nothing else.

  ## Why this is not a new IR

  `RotN.denote` is defined as

      denote n r = rotOf r.theta (axisMat n r.axis)

  with `rotOf` (`PauliRotation/Semantics/Core.lean:52`) and `axisMat`
  (`PauliRotation/Semantics/Core.lean:140`) taken VERBATIM from the existing Pauli-rotation
  semantics.  `Rot.denote` (`Core.lean:172`) is the SAME expression at the SAME two functions —
  the only difference is which `θ` is fed in.  `rotOf` already accepts an ARBITRARY real angle, so
  no new denotational machinery is created here; §6 re-derives the merge / cancel / commute laws
  by direct application of the existing `rotOf_mul_same`, `rotOf_cancel`, `rotOf_comm`
  (`Core.lean:78,91,97`).  That reuse is the content of the claim "the extended rotations live in
  the PPM rotation layer": they are values of the layer's own semantic function.

  §3 proves the embedding `ofRot` (`AngleDepth.lean:200`) is semantics-preserving at all three
  granularities (`denote_ofRot`, `denoteSeq_ofRot_map`, `denoteLayer_ofRot_map`,
  `denoteProg_ofRotProg`), so every existing `Rot` / `RotLayer` / `RotProg` program is a `RotN`
  program WITH THE SAME MATRIX.  §4/§5 prove the converse direction and close the loop:

      depth_le_three_iff_expressible_in_Rot :
        magicDepth rs ≤ 3  ↔  ∃ out : List Rot, rs = out.map ofRot ∧ ∀ n, ⟦rs⟧ = ⟦out⟧

  — an IFF, with the `≤ 3` side producing the ACTUAL `List Rot` (not merely `isSome`), the
  syntactic identity `rs = out.map ofRot`, and equality of denotations at every width.  So `RotN`
  is a CONSERVATIVE EXTENSION of the existing rotation IR, and the depth parameter is meaningful
  in both directions.

  ## ⚠ HONEST SCOPE — read before citing anything here

  * **"Lives in PPM" here means EXPRESSIBILITY AND SEMANTICS, not fault-tolerant realizability.**
    A rotation at depth `exp > 3` is a perfectly good value of `rotOf`, and its denotation is
    exact (`denote_rungRot`, no ε).  It is NOT free on a surface-code substrate: `π/2^e` for
    `e ≥ 4` is not in Clifford+T, so realizing it costs MAGIC-STATE SYNTHESIS (Ross–Selinger), a
    T-count that grows like `O(log(1/ε))` per rotation.  This repo does NOT axiomatize that; it is
    carried as a NAMED CONTRACT in the `CliffordTToPPMProgContract` style
    (`PPM/Gadgets/QFT/AQFTCliffordTBoundary.lean:60`).  Nothing in this file discharges, prices, or
    weakens that obligation, and nothing here should be read as a free lunch.
  * **No lowering.**  This module does NOT lower a `RotN` to a `PPMProg`.  The repo's lowering
    `PauliRotation/Compiler/ToPPM/Lowering.lean:91 lowerRot` is total over the four `RAngle`
    constructors only and has no arm for depth ≥ 4.
  * **No QFT identity.**  §7 gives the ladder-rung ROTATION `rungRot d axis` and proves its
    denotation is exactly `rotOf (π/2^(d+2)) (axisMat n axis)`.  It does NOT prove any equality
    with `uc_eval (BaseUCom.QFTinv m)`; assembling the rungs into the inverse QFT and welding that
    to `uc_eval` is a DIFFERENT module's job and is not done here.
  * **No T-count.**  `magicDepth` is a syntactic maximum, inherited from `AngleDepth`.  The
    identity "`countPi8` IS the T-count" (`Resource/RotationCount.lean:46`) holds because `RAngle`
    is a finite enum; it does not survive to `RAngleN` and is not claimed.
  * **The negative statements are about the `ofRot` IMAGE, and are SINGLE-rotation.**
    `rungRot_exact_but_not_in_Rot_image` and `demoHigh_exact_and_not_in_Rot_image` say that a
    depth-`≥ 4` rotation is not `ofRot s` for any single `s : Rot`, and that its ANGLE is not an
    `RAngle` value (reusing `AngleDepth.RAngleN_not_representable`).  They do NOT say that no
    SEQUENCE of `Rot` rotations has the same denotation — that is a stronger claim, it is false in
    general for approximations, and it is not proved anywhere in this repo.
  * **Layer order.**  `denoteLayer` mirrors `RotLayer.denote` (list-order product) and `denoteSeq`
    mirrors `seqDenote` (`Compiler/Scheduler.lean:74`, later rotations on the LEFT).  These two
    orders differ unless the axes commute; that asymmetry is inherited verbatim, not repaired.
  * **This module is not in `FormalRV.lean`.**  It is a leaf; the author was scoped to one file
    and must not edit the build root.

  §1 does the NUMERIC VALIDATION FIRST, per the repo's standing rule: `Float` checks that the
  depth-4 angle and the `(0,0)` entry `e^{-iθ}` of `rotOf θ Z` are what they should be, that the
  entry is unit-modulus, and — the negative control — that depth 4 is separated from EVERY depth
  `≤ 3`, followed by decidable round-trip `#guard`s on concrete programs.
-/
import FormalRV.Descent.AngleDepth

namespace FormalRV.Descent.RotN

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Descent.AngleDepth
open Matrix

/-! ## §1. NUMERIC VALIDATION FIRST (before any proof). -/

private def piF : Float := 3.14159265358979323846

private def angF (e : Nat) : Float := piF / (2.0 ^ e.toFloat)

private def reF (e : Nat) : Float := Float.cos (angF e)
private def imF (e : Nat) : Float := -(Float.sin (angF e))

#guard (angF 0 - 3.141592653589793).abs < 1e-12
#guard (angF 3 - 0.39269908169872414).abs < 1e-12
#guard (angF 4 - 0.19634954084936207).abs < 1e-12
#guard (reF 4 - 0.9807852804032304).abs < 1e-12
#guard (imF 4 + 0.19509032201612825).abs < 1e-12
#guard (reF 3 - 0.9238795325112867).abs < 1e-12
#guard (imF 3 + 0.3826834323650898).abs < 1e-12
#guard ((reF 4) * (reF 4) + (imF 4) * (imF 4) - 1.0).abs < 1e-12
#guard ((reF 3) * (reF 3) + (imF 3) * (imF 3) - 1.0).abs < 1e-12
#guard (reF 4 - reF 0).abs > 1e-3
#guard (reF 4 - reF 1).abs > 1e-3
#guard (reF 4 - reF 2).abs > 1e-3
#guard (reF 4 - reF 3).abs > 1e-3
#guard (reF 3 - reF 2).abs > 1e-3

/-! ### Syntactic round trips. -/

def demoCliffPair : List Rot :=
  [⟨false, RAngle.piQuarter, [⟨0, PKind.x⟩, ⟨1, PKind.x⟩]⟩,
   ⟨true,  RAngle.piHalf,    [⟨2, PKind.z⟩]⟩]

#guard (demoCliffPair.map ofRot).map RotN.angle == [(⟨2⟩ : RAngleN), ⟨1⟩]
#guard (demoCliffPair.map ofRot).map RotN.axis == demoCliffPair.map Rot.axis
#guard (demoCliffPair.map ofRot).map RotN.neg == demoCliffPair.map Rot.neg
#guard magicDepth (demoCliffPair.map ofRot) == 2
#guard toRots? (demoCliffPair.map ofRot) == some demoCliffPair
#guard (toRots? (demoLow ++ demoCliffPair.map ofRot)).map (List.map ofRot)
        == some (demoLow ++ demoCliffPair.map ofRot)
#guard (toRots? (demoHigh ++ demoCliffPair.map ofRot)).isSome == false
#guard magicDepth (demoHigh ++ demoCliffPair.map ofRot) == 4
#guard magicDepth (demoLow ++ demoCliffPair.map ofRot) == 3

/-! ## §2. The denotation — `rotOf` and `axisMat` REUSED VERBATIM. -/

noncomputable def denote (n : Nat) (r : RotN) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  rotOf r.theta (axisMat n r.axis)

theorem denote_def (n : Nat) (r : RotN) :
    denote n r = rotOf r.theta (axisMat n r.axis) := rfl

noncomputable def denoteSeq (n : Nat) : List RotN → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | []      => 1
  | r :: rs => denoteSeq n rs * denote n r

noncomputable def denoteLayer (n : Nat) (L : RotNLayer) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (L.map (denote n)).prod

noncomputable def denoteProg (n : Nat) : RotNProg → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | []     => 1
  | L :: p => denoteProg n p * denoteLayer n L

@[simp] theorem denoteSeq_nil (n : Nat) : denoteSeq n [] = 1 := rfl

theorem denoteSeq_cons (n : Nat) (r : RotN) (rs : List RotN) :
    denoteSeq n (r :: rs) = denoteSeq n rs * denote n r := rfl

@[simp] theorem denoteLayer_nil (n : Nat) : denoteLayer n [] = 1 := rfl

theorem denoteLayer_cons (n : Nat) (r : RotN) (L : RotNLayer) :
    denoteLayer n (r :: L) = denote n r * denoteLayer n L := by
  simp [denoteLayer]

@[simp] theorem denoteProg_nil (n : Nat) : denoteProg n [] = 1 := rfl

theorem denoteSeq_append (n : Nat) (rs ss : List RotN) :
    denoteSeq n (rs ++ ss) = denoteSeq n ss * denoteSeq n rs := by
  induction rs with
  | nil => simp [denoteSeq]
  | cons r t ih =>
      show denoteSeq n (t ++ ss) * denote n r = _
      rw [ih, Matrix.mul_assoc]
      rfl

theorem denoteProg_append (n : Nat) (p q : RotNProg) :
    denoteProg n (p ++ q) = denoteProg n q * denoteProg n p := by
  induction p with
  | nil => simp [denoteProg]
  | cons L t ih =>
      show denoteProg n (t ++ q) * denoteLayer n L = _
      rw [ih, Matrix.mul_assoc]
      rfl

/-! ## §3. The embedding is semantics-preserving (conservative extension). -/

theorem denote_ofRot (n : Nat) (r : Rot) : denote n (ofRot r) = Rot.denote n r := by
  unfold denote Rot.denote
  rw [ofRot_theta]
  rfl

theorem denoteSeq_ofRot_map (n : Nat) (rs : List Rot) :
    denoteSeq n (rs.map ofRot) = seqDenote n rs := by
  induction rs with
  | nil => rfl
  | cons r t ih =>
      show denoteSeq n (t.map ofRot) * denote n (ofRot r) = _
      rw [ih, denote_ofRot]
      rfl

theorem denoteLayer_ofRot_map (n : Nat) (L : RotLayer) :
    denoteLayer n (L.map ofRot) = RotLayer.denote n L := by
  unfold denoteLayer RotLayer.denote
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun r _ => denote_ofRot n r))

theorem denoteProg_ofRotProg (n : Nat) (p : RotProg) :
    denoteProg n (p.map (List.map ofRot)) = RotProg.denote n p := by
  induction p with
  | nil => rfl
  | cons L t ih =>
      show denoteProg n (t.map (List.map ofRot)) * denoteLayer n (L.map ofRot) = _
      rw [ih, denoteLayer_ofRot_map]
      rfl

/-! ## §4. Down-conversion is semantics-preserving. -/

theorem denote_toRot? {r : RotN} {r' : Rot} (h : r.toRot? = some r') (n : Nat) :
    Rot.denote n r' = denote n r := by
  unfold Rot.denote denote
  rw [RotN.toRot?_theta h, RotN.toRot?_axis h]

theorem seqDenote_toRots? {rs : List RotN} {out : List Rot} (h : toRots? rs = some out) (n : Nat) :
    seqDenote n out = denoteSeq n rs := by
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
          show seqDenote n t' * Rot.denote n r' = denoteSeq n t * denote n r
          rw [ih ht, denote_toRot? hr]

/-! ## §5. The image characterisation — depth ≤ 3 in BOTH directions. -/

theorem ofRAngle_toRAngle? {r : RAngleN} {a : RAngle} (h : toRAngle? r = some a) :
    ofRAngle a = r := by
  obtain ⟨e⟩ := r
  match e with
  | 0 => simp [toRAngle?] at h; subst h; rfl
  | 1 => simp [toRAngle?] at h; subst h; rfl
  | 2 => simp [toRAngle?] at h; subst h; rfl
  | 3 => simp [toRAngle?] at h; subst h; rfl
  | (k + 4) => simp [toRAngle?] at h

theorem ofRot_toRot? {r : RotN} {r' : Rot} (h : r.toRot? = some r') : ofRot r' = r := by
  unfold RotN.toRot? at h
  cases ha : toRAngle? r.angle with
  | none => rw [ha] at h; simp at h
  | some a =>
      rw [ha] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      show (⟨r.neg, ofRAngle a, r.axis⟩ : RotN) = r
      rw [ofRAngle_toRAngle? ha]

theorem map_ofRot_toRots? {rs : List RotN} {out : List Rot} (h : toRots? rs = some out) :
    out.map ofRot = rs := by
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
          simp only [List.map_cons, ofRot_toRot? hr, ih ht]

theorem map_map_ofRot_toRotProg? {p : RotNProg} {q : RotProg} (h : toRotProg? p = some q) :
    q.map (List.map ofRot) = p := by
  induction p generalizing q with
  | nil => cases h; rfl
  | cons L t ih =>
      revert h
      show (match toRots? L, toRotProg? t with
              | some L', some q' => some (L' :: q')
              | _, _ => none) = some q → _
      cases hL : toRots? L with
      | none => intro h; simp at h
      | some L' =>
        cases ht : toRotProg? t with
        | none => intro h; simp at h
        | some t' =>
          intro h
          simp only [Option.some.injEq] at h
          cases h
          simp only [List.map_cons, map_ofRot_toRots? hL, ih ht]

theorem magicDepthProg_ofRotProg_map (q : RotProg) :
    magicDepthProg (q.map (List.map ofRot)) ≤ 3 := by
  rw [magicDepthProg_le_iff]
  intro L hL
  obtain ⟨L₀, _, rfl⟩ := List.mem_map.mp hL
  exact magicDepth_ofRot_map L₀

theorem depth_le_three_iff_expressible_in_Rot (rs : List RotN) :
    magicDepth rs ≤ 3 ↔
      ∃ out : List Rot, rs = out.map ofRot ∧ ∀ n : Nat, denoteSeq n rs = seqDenote n out := by
  constructor
  · intro hd
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp ((toRots?_isSome_iff rs).mpr hd)
    exact ⟨out, (map_ofRot_toRots? hout).symm, fun n => (seqDenote_toRots? hout n).symm⟩
  · rintro ⟨out, rfl, -⟩
    exact magicDepth_ofRot_map out

theorem depthProg_le_three_iff_expressible_in_RotProg (p : RotNProg) :
    magicDepthProg p ≤ 3 ↔
      ∃ q : RotProg, p = q.map (List.map ofRot) ∧
        ∀ n : Nat, denoteProg n p = RotProg.denote n q := by
  constructor
  · intro hd
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((toRotProg?_isSome_iff p).mpr hd)
    refine ⟨q, (map_map_ofRot_toRotProg? hq).symm, fun n => ?_⟩
    rw [(map_map_ofRot_toRotProg? hq).symm, denoteProg_ofRotProg]
  · rintro ⟨q, rfl, -⟩
    exact magicDepthProg_ofRotProg_map q

/-! ## §6. The rotation algebra, inherited from the angle-general `rotOf`. -/

theorem denote_eq_Rot_denote_of_theta_axis (n : Nat) (r : RotN) (s : Rot)
    (hθ : s.theta = r.theta) (ha : s.axis = r.axis) :
    Rot.denote n s = denote n r := by
  unfold Rot.denote denote
  rw [hθ, ha]

def inv (r : RotN) : RotN := { r with neg := !r.neg }

@[simp] theorem inv_axis (r : RotN) : (inv r).axis = r.axis := rfl

theorem inv_theta (r : RotN) : (inv r).theta = -r.theta := by
  cases r with
  | mk neg angle axis => cases neg <;> simp [RotN.theta, inv]

theorem denote_mul_same_axis (n : Nat) (r s : RotN) (h : r.axis = s.axis) :
    denote n r * denote n s = rotOf (r.theta + s.theta) (axisMat n r.axis) := by
  unfold denote
  rw [h, rotOf_mul_same (axisMat_mul_self n s.axis)]

theorem denote_mul_inv (n : Nat) (r : RotN) : denote n r * denote n (inv r) = 1 := by
  rw [denote_mul_same_axis n r (inv r) rfl, inv_theta, add_neg_cancel, rotOf_zero]

theorem denote_comm (n : Nat) (r s : RotN)
    (h : axisMat n r.axis * axisMat n s.axis = axisMat n s.axis * axisMat n r.axis) :
    denote n r * denote n s = denote n s * denote n r :=
  rotOf_comm h _ _

theorem denote_exp_zero (n : Nat) (r : RotN) (h : r.angle.exp = 0) : denote n r = -1 := by
  have hv : r.angle.val = Real.pi := by
    unfold RAngleN.val; rw [h]; norm_num
  unfold denote RotN.theta
  cases hneg : r.neg <;> simp [hv]

/-! ## §7. The exact inverse-QFT ladder rung, as a PPM rotation. -/

def rungRot (d : Nat) (axis : PauliProduct) : RotN := ⟨false, rungAngle d, axis⟩

theorem rungRot_theta (d : Nat) (axis : PauliProduct) :
    (rungRot d axis).theta = Real.pi / 2 ^ (d + 2) := by
  unfold RotN.theta rungRot
  simp [RAngleN.val, rungAngle]

theorem denote_rungRot (n d : Nat) (axis : PauliProduct) :
    denote n (rungRot d axis) = rotOf (Real.pi / 2 ^ (d + 2)) (axisMat n axis) := by
  rw [denote_def, rungRot_theta]
  rfl

theorem rungRot_exact_but_not_in_Rot_image (n d : Nat) (axis : PauliProduct) (hd : 2 ≤ d) :
    denote n (rungRot d axis) = rotOf (Real.pi / 2 ^ (d + 2)) (axisMat n axis) ∧
      ¬ (magicDepth [rungRot d axis] ≤ 3) ∧
      (∀ s : Rot, ofRot s ≠ rungRot d axis) := by
  refine ⟨denote_rungRot n d axis, ?_, ?_⟩
  · show ¬ (max (d + 2) 0 ≤ 3)
    omega
  · intro s hs
    have h1 : (ofRAngle s.angle).exp = d + 2 := congrArg (fun r => r.angle.exp) hs
    have h2 := ofRAngle_exp_le_three s.angle
    omega

/-! ## §8. Adjacent-band witnesses at the DENOTATION level. -/

theorem denoteSeq_demoLow (n : Nat) :
    denoteSeq n demoLow = seqDenote n [(⟨false, RAngle.piEighth, [⟨0, PKind.z⟩]⟩ : Rot)] := by
  show denoteSeq n (([⟨false, RAngle.piEighth, [⟨0, PKind.z⟩]⟩] : List Rot).map ofRot) = _
  exact denoteSeq_ofRot_map n _

theorem demoHigh_exact_and_not_in_Rot_image :
    (∀ n : Nat, denoteSeq n demoHigh = rotOf (Real.pi / 16) (axisMat n [⟨0, PKind.z⟩])) ∧
      (∀ a : RAngle, a.val ≠ (⟨4⟩ : RAngleN).val) ∧
      (∀ r ∈ demoHigh, ∀ s : Rot, ofRot s ≠ r) ∧
      magicDepth demoHigh = 4 ∧ (toRots? demoHigh).isSome = false := by
  refine ⟨fun n => ?_, fun a => RAngleN_not_representable (by decide) a, ?_, by decide, by decide⟩
  · show (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        * denote n ⟨false, ⟨4⟩, [⟨0, PKind.z⟩]⟩ = _
    rw [one_mul, denote_def]
    congr 1
    unfold RotN.theta
    norm_num [RAngleN.val]
  · intro r hr s hs
    have hr' : r = ⟨false, ⟨4⟩, [⟨0, PKind.z⟩]⟩ := by simpa [demoHigh] using hr
    subst hr'
    have h1 : (ofRAngle s.angle).exp = 4 := congrArg (fun x => x.angle.exp) hs
    have h2 := ofRAngle_exp_le_three s.angle
    omega

/-! ## §9. Gates. -/

#verify_clean FormalRV.Descent.RotN.denote_def
#verify_clean FormalRV.Descent.RotN.denoteSeq_nil
#verify_clean FormalRV.Descent.RotN.denoteSeq_cons
#verify_clean FormalRV.Descent.RotN.denoteLayer_nil
#verify_clean FormalRV.Descent.RotN.denoteLayer_cons
#verify_clean FormalRV.Descent.RotN.denoteProg_nil
#verify_clean FormalRV.Descent.RotN.denoteSeq_append
#verify_clean FormalRV.Descent.RotN.denoteProg_append
#verify_clean FormalRV.Descent.RotN.denote_ofRot
#verify_clean FormalRV.Descent.RotN.denoteSeq_ofRot_map
#verify_clean FormalRV.Descent.RotN.denoteLayer_ofRot_map
#verify_clean FormalRV.Descent.RotN.denoteProg_ofRotProg
#verify_clean FormalRV.Descent.RotN.denote_toRot?
#verify_clean FormalRV.Descent.RotN.seqDenote_toRots?
#verify_clean FormalRV.Descent.RotN.ofRAngle_toRAngle?
#verify_clean FormalRV.Descent.RotN.ofRot_toRot?
#verify_clean FormalRV.Descent.RotN.map_ofRot_toRots?
#verify_clean FormalRV.Descent.RotN.map_map_ofRot_toRotProg?
#verify_clean FormalRV.Descent.RotN.magicDepthProg_ofRotProg_map
#verify_clean FormalRV.Descent.RotN.depth_le_three_iff_expressible_in_Rot
#verify_clean FormalRV.Descent.RotN.depthProg_le_three_iff_expressible_in_RotProg
#verify_clean FormalRV.Descent.RotN.denote_eq_Rot_denote_of_theta_axis
#verify_clean FormalRV.Descent.RotN.inv_axis
#verify_clean FormalRV.Descent.RotN.inv_theta
#verify_clean FormalRV.Descent.RotN.denote_mul_same_axis
#verify_clean FormalRV.Descent.RotN.denote_mul_inv
#verify_clean FormalRV.Descent.RotN.denote_comm
#verify_clean FormalRV.Descent.RotN.denote_exp_zero
#verify_clean FormalRV.Descent.RotN.rungRot_theta
#verify_clean FormalRV.Descent.RotN.denote_rungRot
#verify_clean FormalRV.Descent.RotN.rungRot_exact_but_not_in_Rot_image
#verify_clean FormalRV.Descent.RotN.denoteSeq_demoLow
#verify_clean FormalRV.Descent.RotN.demoHigh_exact_and_not_in_Rot_image

end FormalRV.Descent.RotN
