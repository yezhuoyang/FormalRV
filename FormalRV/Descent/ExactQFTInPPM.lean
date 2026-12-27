import FormalRV.Descent.RotN
import FormalRV.Descent.RealDictionary

/-!
# Exact inverse QFT as a depth-parametric rotation list

This module writes the exact inverse-QFT rotation list `exactIQFTRots m`, every ladder rung kept, in the
depth-parametric rotation IR of `Descent/RotN.lean`. A controlled phase at distance `d` becomes three `Z`
rotations at angle `π / 2 ^ (d + 2)`, with the factor of 4 isolated in `quarter_angle` and the case
`d = 1` matched to `csDagRots` by `cpRungRots_one_eq_csDagRots`. `exactIQFT_denote` and
`uc_eval_QFTinv_eq_exactIQFT` identify `denoteSeq m (exactIQFTRots m)` with
`revPerm m * uc_eval (BaseUCom.QFTinv m)` up to one explicit nonzero scalar, with no error term. The list
has no SWAPs and no lowering to `PPMProg`, and its rotations leave the Clifford+T alphabet.

The banded `aqft2Rots` keeps only the `d = 1` rungs because the angle alphabet `RAngle` (`π`, `π/2`,
`π/4`, `π/8`) cannot name `π/2^e` for `e ≥ 4`. That is a limit of the syntax type, not of the
denotation: `rotOf` takes any real angle, and `Descent/AngleDepth.lean` has `RAngleN.val = π / 2 ^ exp`.

## §A. Angle conventions

1. Circuit rung angle `λ`: `inverse_qft_phase_ladder n t` emits `controlled_Rz j t (-(π / 2 ^ (j - t)))`
   for `t < j < n`, so the rung at distance `d = j - t` has `λ = −π/2^d` (`ladderTriples` reads the
   triples `(control, target, d)` off the definition).
2. `BaseUCom.controlled_Rz q t lam` puts its single-qubit rotations at `lam/2`; that halving is inside
   `controlled_Rz_dictionary`, stated for any real `lam`.
3. The matched diagonal form is `cphaseLSB n j t (−π/2^d)`, in the rotation IR's LSB index order.
4. Full-angle rotation `θ`: `rotOf θ P = cos θ·1 − i·sin θ·P = e^{−iθP}`. With `x = (1 − z)/2`,
   `e^{iλ x_a x_b} = e^{iλ/4} · e^{−i(λ/4)z_a} · e^{−i(λ/4)z_b} · e^{+i(λ/4)z_a z_b}`, so the rung at
   `λ = −π/2^d` is three `Z`-type rotations at `θ = π / 2 ^ (d + 2)` (signs `−, −, +`) times the global
   phase `e^{+iθ}`. The factor 4 is `quarter_angle : 4 · (π/2^(d+2)) = π/2^d`, used once, in
   `denoteSeq_cpRungRots`; at `d = 1` this is `csDagRots` (three `π/8` rotations), proved correct
   independently by `csDag_rots_denote`.

## §B. What is proved

For every `0 < m`, `exactIQFT_denote` gives
`denoteSeq m (exactIQFTRots m) = (exactIQFTPhase m / (√2/2)^m) • (revPerm m * uc_eval (BaseUCom.QFTinv m))`,
and `uc_eval_QFTinv_eq_exactIQFT` is its inverse form (`exactIQFTPhase_ne_zero`, `sqrt2_half_pow_ne_zero`).
`BaseUCom.QFTinv` is reached through `real_QFTinv_layer_bridge`. `uc_eval` is MSB-first and the rotation IR
LSB-first, so dictionary entries carry `revPerm n * _ * revPerm n`; here one `revPerm` is consumed by the
circuit's bit-reversal SWAP cascade (`bit_reversal_swaps_eq_revPerm`), as in
`real_QFTinv_layer_dictionary`.

## §C. Scope

* `exactIQFTRots m` holds every rotation and Hadamard of the countdown half of
  `bit_reversal_swaps m ; countdown m m` (`real_QFTinv_layer_decomp`) and no SWAPs; the SWAP half is the
  remaining `revPerm m`. Identifying the rotation rendering `bitRevRots` with `revPerm m` is not done here.
* Rotations at depth `e ≥ 4` are expressible and exactly denoted but are not Clifford+T; realizing them
  needs magic-state synthesis (`O(log(1/ε))` T gates each). §5 proves they leave the alphabet
  (`exactIQFT_escapes_RAngle`); it does not discharge their cost.
* There is no lowering to `PPMProg`, no T-count (`magicDepth` is a syntactic maximum, not a cost model)
  and no success-probability claim.
* `QFTinv` is not proved equal to `IQFT_matrix` here; that is `uc_eval_QFTinv_eq_IQFT_matrix`.
-/

namespace FormalRV.Descent.ExactQFTInPPM

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Framework
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.RotN (denote denoteSeq denoteSeq_append denoteSeq_ofRot_map)
open FormalRV.Descent.Dictionary (cphaseLSB revPerm revPerm_mul_self)
open FormalRV.Descent.RealDictionary (ladderFoldLSB countdownLSB)
open Matrix

set_option maxHeartbeats 1000000

/-! ## §0. The syntax.

Defined before §1 so that §1 can measure the actual objects rather than a paraphrase. -/

/-- **The exact ladder rung, as three Pauli rotations.**  The controlled phase at
`λ = −π/2^d` on wires `x < y`, written in the depth-parametric rotation IR: three `Z`-type
rotations at full angle `π/2^(d+2)` with signs `−, −, +`.

The exponent `d + 2` is the whole point (see §A.4): `d = 1` gives `π/8`, the last angle the
four-constructor `RAngle` can name; `d ≥ 2` leaves it. -/
def cpRungRots (d x y : Nat) : List RotN :=
  [⟨true,  ⟨d + 2⟩, [⟨x, PKind.z⟩]⟩,
   ⟨true,  ⟨d + 2⟩, [⟨y, PKind.z⟩]⟩,
   ⟨false, ⟨d + 2⟩, [⟨x, PKind.z⟩, ⟨y, PKind.z⟩]⟩]

/-- **The exact (unbanded) phase ladder for one target.**  Controls `t+1 … n−1`, in that order,
each at its own distance `k − t`.  Nothing is dropped — contrast `aqftLadderLow`
(`aqftLadderLow` in `FormalRV/PauliRotation/Compiler/QFTLadder.lean`), which keeps only the single `d = 1` rung per target.

The index list `List.range' (t + 1) (n - (t + 1))` is copied from
`RealDictionary.ladderFoldLSB` (`FormalRV/Descent/RealDictionary.lean`), which in turn comes from the
repo's own `ControlledRzCommute.inverse_qft_phase_ladder_uc_eval_fold`, so the control order is
the real circuit's, not a choice made here. -/
def cpLadderRots (n t : Nat) : List RotN :=
  (List.range' (t + 1) (n - (t + 1))).flatMap (fun k => cpRungRots (k - t) t k)

/-- The repo's Clifford Hadamard (`GateDictionary.hGate`, three `π/4` rotations) embedded into the
depth-parametric IR.  Reused verbatim; no new Hadamard is defined here. -/
def hRots (t : Nat) : List RotN := ((hGate t).flatten).map ofRot

/-- **One target's full stage**: the exact phase ladder, then the Hadamard — the rotation-level
mirror of `SQIRPort.inverse_qft_phase_ladder n t`. -/
def exactLadderRots (n t : Nat) : List RotN := cpLadderRots n t ++ hRots t

/-- The countdown over targets `k−1 … 0`, mirroring `SQIRPort.real_QFTinv_layer.countdown n k`. -/
def exactCountdownRots (n : Nat) : Nat → List RotN
  | 0     => []
  | k + 1 => exactLadderRots n k ++ exactCountdownRots n k

/-- **The exact inverse QFT on `m` wires, as a rotation list.**  Every rung kept, every
Hadamard kept.  (The circuit's leading bit-reversal SWAP cascade is not here — see §C.) -/
def exactIQFTRots (m : Nat) : List RotN := exactCountdownRots m m

/-! ## §1. Numeric validation first (before any proof).

Per the repo's standing rule, and because the object under test is exactly where a factor-4
convention collision was shipped before. -/

private def piF : Float := 3.14159265358979323846
private def angF (e : Nat) : Float := piF / (2.0 ^ e.toFloat)

/-! **The convention check.**  `4 · (π/2^(d+2)) = π/2^d`, numerically, at `d = 0 … 5`.  This is
`quarter_angle`, the one place the factor of 4 lives. -/
#guard (angF 2 * 4.0 - angF 0).abs < 1e-12
#guard (angF 3 * 4.0 - angF 1).abs < 1e-12
#guard (angF 4 * 4.0 - angF 2).abs < 1e-12
#guard (angF 5 * 4.0 - angF 3).abs < 1e-12
#guard (angF 6 * 4.0 - angF 4).abs < 1e-12
#guard (angF 7 * 4.0 - angF 5).abs < 1e-12

/-! **Negative control for the convention check.**  The adjacent conventions are not numerically
compatible, so the six `#guard`s above are not passing for a trivial reason: `2·(π/2^(d+2))` and
`8·(π/2^(d+2))` both miss `π/2^d` by a wide margin. -/
#guard (angF 4 * 2.0 - angF 2).abs > 1e-2
#guard (angF 4 * 8.0 - angF 2).abs > 1e-2
#guard (angF 3 * 2.0 - angF 1).abs > 1e-2
#guard (angF 3 * 8.0 - angF 1).abs > 1e-2

/-- The argument of the rung's diagonal entry on the both-bits-set state, computed two ways.
`rotProdArg d` is what the three rotations give: each contributes `e^{−iθ}` there (`θ = π/2^(d+2)`
— all three `Z`-signs multiply to `+1` on that state), so their product is `e^{−3iθ}`.
`targetArg d` is what `denoteSeq_cpRungRots` claims: the global phase `e^{+iθ}` times the
controlled-phase entry `e^{−i·π/2^d}`.  Their agreement is the factor-4 convention again, now
stated on the physical phase rather than on the angle. -/
private def rotProdArg (d : Nat) : Float := -3.0 * angF (d + 2)
private def targetArg (d : Nat) : Float := angF (d + 2) - angF d

#guard (rotProdArg 0 - targetArg 0).abs < 1e-12
#guard (rotProdArg 1 - targetArg 1).abs < 1e-12
#guard (rotProdArg 2 - targetArg 2).abs < 1e-12
#guard (rotProdArg 5 - targetArg 5).abs < 1e-12
#guard (Float.cos (rotProdArg 3) - Float.cos (targetArg 3)).abs < 1e-12
#guard (Float.sin (rotProdArg 3) - Float.sin (targetArg 3)).abs < 1e-12
#guard (Float.cos (rotProdArg 3) * Float.cos (rotProdArg 3)
          + Float.sin (rotProdArg 3) * Float.sin (rotProdArg 3) - 1.0).abs < 1e-12
-- the `d = 1` entry is the repo's own CS†: `e^{−3iπ/8}`, i.e. `cos(3π/8) = 0.38268343236508984`
#guard (Float.cos (rotProdArg 1) - 0.38268343236508984).abs < 1e-12
#guard (Float.sin (rotProdArg 1) + 0.9238795325112867).abs < 1e-12

/-! **Adjacent-band negative control on the entry.**  The `d`-rung argument is well separated
from the `d±1` rung arguments, and from the results of the wrong multipliers `2` and `8`, so the
checks above cannot be satisfied by an off-by-one in `d` or by a mis-scaled convention. -/
#guard (rotProdArg 2 - targetArg 1).abs > 1e-2
#guard (rotProdArg 2 - targetArg 3).abs > 1e-2
#guard (rotProdArg 3 - targetArg 2).abs > 1e-2
#guard (-2.0 * angF 4 - targetArg 2).abs > 1e-2
#guard (-8.0 * angF 4 - targetArg 2).abs > 1e-2

/-! ### §1.2 Structural round trips on the actual syntax, at `m = 2, 3, 4`. -/

/-- The `(control, target, distance)` triples our ladder emits, read back out of the ZZ rotation
of each rung.  Compared below against `RealDictionary.ladderTriples`, which reads the same triples
straight off the real circuit `SQIRPort.inverse_qft_phase_ladder`. -/
def cpLadderReadout (n t : Nat) : List (Nat × Nat × Nat) :=
  (cpLadderRots n t).filterMap (fun r =>
    match r.axis with
    | [⟨a, PKind.z⟩, ⟨b, PKind.z⟩] => some (b, a, r.angle.exp - 2)
    | _ => none)

/-! **The cross-check.**  Our rungs and the real circuit's rungs are the same
`(control, target, distance)` data at `n = 3, 4`. -/
#guard cpLadderReadout 3 0 == FormalRV.Descent.RealDictionary.ladderTriples 3 0
#guard cpLadderReadout 3 1 == FormalRV.Descent.RealDictionary.ladderTriples 3 1
#guard cpLadderReadout 3 2 == FormalRV.Descent.RealDictionary.ladderTriples 3 2
#guard cpLadderReadout 4 0 == FormalRV.Descent.RealDictionary.ladderTriples 4 0
#guard cpLadderReadout 4 1 == FormalRV.Descent.RealDictionary.ladderTriples 4 1
#guard cpLadderReadout 4 2 == FormalRV.Descent.RealDictionary.ladderTriples 4 2
#guard cpLadderReadout 4 3 == FormalRV.Descent.RealDictionary.ladderTriples 4 3

/-! Negative control: the readout is not constantly equal to whatever it is handed. -/
#guard cpLadderReadout 4 0 != FormalRV.Descent.RealDictionary.ladderTriples 4 1
#guard cpLadderReadout 3 0 != FormalRV.Descent.RealDictionary.ladderTriples 4 0

/-! Sizes: `3` rotations per rung, `3` per Hadamard, `m(m−1)/2` rungs and `m` Hadamards. -/
#guard (exactIQFTRots 1).length == 3
#guard (exactIQFTRots 2).length == 9
#guard (exactIQFTRots 3).length == 18
#guard (exactIQFTRots 4).length == 30
#guard (exactIQFTRots 5).length == 45

/-! The magic depths: `m + 1` from `m = 2` on (the deepest rung is `d = m−1`, exponent `m+1`),
and `2` below that (only Hadamards). -/
#guard magicDepth (exactIQFTRots 0) == 0
#guard magicDepth (exactIQFTRots 1) == 2
#guard magicDepth (exactIQFTRots 2) == 3
#guard magicDepth (exactIQFTRots 3) == 4
#guard magicDepth (exactIQFTRots 4) == 5
#guard magicDepth (exactIQFTRots 5) == 6
#guard magicDepth (exactIQFTRots 8) == 9

/-! **The escape, measured.**  `m ≤ 2` still converts into the four-angle IR; `m ≥ 3` does not.
(`toRots?` is `AngleDepth`'s down-conversion, `some` iff every angle is `RAngle`-nameable.) -/
#guard (toRots? (exactIQFTRots 1)).isSome == true
#guard (toRots? (exactIQFTRots 2)).isSome == true
#guard (toRots? (exactIQFTRots 3)).isSome == false
#guard (toRots? (exactIQFTRots 4)).isSome == false
#guard (toRots? (exactIQFTRots 8)).isSome == false

/-! The per-target rung counts at `m = 3`: `2, 1, 0` rungs (times 3 rotations each).  The banded
object the repo already had keeps only one rung per target, so it is strictly smaller. -/
#guard (List.range 3).map (fun t => (cpLadderRots 3 t).length) == [6, 3, 0]

/-! ## §2. The rung, semantically — the one place the factor of 4 is used. -/

/-- **The factor of 4.**  `4 · (π/2^(d+2)) = π/2^d`: the Litinski full-angle rotation angle of a
rung is a quarter of that rung's controlled-phase angle.  Isolated as its own theorem because
this identity is exactly where a previous round's convention collision occurred. -/
theorem quarter_angle (d : Nat) :
    (4 : ℝ) * (Real.pi / 2 ^ (d + 2)) = Real.pi / 2 ^ d := by
  have hp : (2 : ℝ) ^ d ≠ 0 := by positivity
  rw [pow_succ, pow_succ]
  field_simp
  ring

/-- `cphaseLSB` with its entry named as a `phaseC` (definitional; recorded so the later rewrites
are not mysterious). -/
theorem cphaseLSB_phaseC (n a b : Nat) (lam : ℝ) :
    cphaseLSB n a b lam = Matrix.diagonal (fun i : Fin (2 ^ n) =>
      if (i : Nat).testBit a && (i : Nat).testBit b then phaseC lam else 1) := rfl

/-- `cphaseLSB` is symmetric in its two wires (the support condition is a conjunction). -/
theorem cphaseLSB_comm (n a b : Nat) (lam : ℝ) :
    cphaseLSB n a b lam = cphaseLSB n b a lam := by
  unfold cphaseLSB
  congr 1
  funext i
  rw [Bool.and_comm]

/-- **The rung dictionary entry, at arbitrary depth.**  Three depth-`(d+2)` `Z`-type
rotations denote exactly the controlled phase at `λ = −π/2^d`, with the single explicit global
phase `e^{+iπ/2^(d+2)}` and no approximation.

This is the generalization of `QFTRows.csDag_rots_denote` (which is the `d = 1` case, at the one
angle `π/8` the old alphabet could name) to every `d`, and it is the reason the exact QFT works:
`Dictionary.controlled_Rz_dictionary` was already stated for an arbitrary real `lam`. -/
theorem denoteSeq_cpRungRots (n d x y : Nat) (hxy : x < y) (hy : y < n) :
    denoteSeq n (cpRungRots d x y)
      = phaseC (Real.pi / 2 ^ (d + 2)) • cphaseLSB n x y (-(Real.pi / 2 ^ d)) := by
  have hx : x < n := by omega
  have hA : (Real.cos (Real.pi / 2 ^ (d + 2)) : ℂ)
      - (Real.sin (Real.pi / 2 ^ (d + 2)) : ℂ) * Complex.I
      = phaseC (-(Real.pi / 2 ^ (d + 2))) := by
    rw [phaseC_eq, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hB : (Real.cos (Real.pi / 2 ^ (d + 2)) : ℂ)
      + (Real.sin (Real.pi / 2 ^ (d + 2)) : ℂ) * Complex.I
      = phaseC (Real.pi / 2 ^ (d + 2)) := by rw [phaseC_eq]
  show ((1 * denote n ⟨false, ⟨d + 2⟩, [⟨x, PKind.z⟩, ⟨y, PKind.z⟩]⟩)
        * denote n ⟨true, ⟨d + 2⟩, [⟨y, PKind.z⟩]⟩)
        * denote n ⟨true, ⟨d + 2⟩, [⟨x, PKind.z⟩]⟩ = _
  rw [Matrix.one_mul]
  simp only [FormalRV.Descent.RotN.denote, RotN.theta, RAngleN.val, Bool.false_eq_true,
    ite_false, ite_true]
  rw [axisMat_single_z_diag n x hx, axisMat_single_z_diag n y hy,
      axisMat_zz_diag n x y hxy hy]
  simp only [rotOf_diagonal, Matrix.diagonal_mul_diagonal]
  rw [cphaseLSB_phaseC,
      show phaseC (Real.pi / 2 ^ (d + 2))
          • Matrix.diagonal (fun i : Fin (2 ^ n) =>
              if (i : Nat).testBit x && (i : Nat).testBit y
              then phaseC (-(Real.pi / 2 ^ d)) else 1)
        = Matrix.diagonal (fun i : Fin (2 ^ n) =>
            phaseC (Real.pi / 2 ^ (d + 2)) *
              (if (i : Nat).testBit x && (i : Nat).testBit y
               then phaseC (-(Real.pi / 2 ^ d)) else 1)) from by
        ext a b
        by_cases hab : a = b <;> simp [hab]]
  congr 1
  funext m
  simp only [Real.cos_neg, Real.sin_neg, zsgn]
  by_cases bt : (m : Nat).testBit x <;>
    by_cases bt' : (m : Nat).testBit y <;>
      simp only [bt, bt', Bool.false_eq_true, Bool.and_true, Bool.and_false,
        ite_true, reduceIte, mul_one, Complex.ofReal_neg, neg_mul,
        sub_neg_eq_add, mul_neg, neg_neg] <;>
      simp only [hA, hB, phaseC_add] <;>
      (congr 1; linarith [quarter_angle d])

/-- **The anchor.**  At `d = 1` the general recipe is the repo's hand-built `csDagRots`
(`csDagRots` in `FormalRV/PauliRotation/Compiler/QFTLadder.lean`) — same signs, same axes, same `π/8` — embedded by `ofRot`.  So the
generalization is pinned to an object whose semantics were proved independently
(`QFTRows.csDag_rots_denote`), rather than only to its own derivation. -/
theorem cpRungRots_one_eq_csDagRots (t : Nat) :
    cpRungRots 1 t (t + 1) = (csDagRots t).map ofRot := rfl

/-- The other direction of the same pin, at the denotation: the `d = 1` instance of
`denoteSeq_cpRungRots` reproduces the existing `csDag_rots_denote` phase `e^{iπ/8}` and the
existing `csDagMat`. -/
theorem denoteSeq_cpRungRots_one (n t : Nat) (ht : t + 1 < n) :
    denoteSeq n (cpRungRots 1 t (t + 1)) = phaseC (Real.pi / 8) • csDagMat n t := by
  rw [cpRungRots_one_eq_csDagRots, denoteSeq_ofRot_map, csDag_rots_denote n t ht]

/-! ## §3. The exact ladder for one target. -/

/-- The global phase of one rung, as a function of target and control. -/
noncomputable def rungPhase (t k : Nat) : ℂ := phaseC (Real.pi / 2 ^ (k - t + 2))

/-- The accumulated global phase of a list of controls, in the same left-multiplying `foldl`
order `RealDictionary.ladderFoldLSB` uses for the matrices. -/
noncomputable def ladderPhaseOf (t : Nat) (l : List Nat) : ℂ :=
  l.foldl (fun (z : ℂ) k => rungPhase t k * z) 1

/-- The phase fold is linear in its seed (ℂ is commutative). -/
theorem foldl_phase_seed (t : Nat) :
    ∀ (l : List Nat) (a : ℂ),
      l.foldl (fun (z : ℂ) k => rungPhase t k * z) a = ladderPhaseOf t l * a := by
  intro l
  induction l with
  | nil => intro a; simp [ladderPhaseOf]
  | cons x xs ih =>
      intro a
      show xs.foldl (fun (z : ℂ) k => rungPhase t k * z) (rungPhase t x * a)
          = ladderPhaseOf t (x :: xs) * a
      rw [ih (rungPhase t x * a)]
      show _ = (xs.foldl (fun (z : ℂ) k => rungPhase t k * z) (rungPhase t x * 1)) * a
      rw [ih (rungPhase t x * 1)]
      ring

/-- The rung entries transport through the whole `foldl`, one rung at a time — the rotation-IR
analogue of `RealDictionary.foldl_gate_dictionary`, with the phases accumulating. -/
theorem denoteSeq_cpRung_fold (n t : Nat) :
    ∀ (l : List Nat), (∀ k ∈ l, t < k ∧ k < n) →
      ∀ A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      denoteSeq n (l.flatMap (fun k => cpRungRots (k - t) t k)) * A
        = (ladderPhaseOf t l)
          • (l.foldl (fun (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) k =>
              cphaseLSB n k t (-(Real.pi / 2 ^ (k - t))) * M) A) := by
  intro l
  induction l with
  | nil => intro _ A; simp [ladderPhaseOf]
  | cons x xs ih =>
      intro hmem A
      obtain ⟨htx, hxn⟩ := hmem x List.mem_cons_self
      rw [List.flatMap_cons, denoteSeq_append,
          denoteSeq_cpRungRots n (x - t) t x htx hxn, cphaseLSB_comm n t x,
          Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
          ih (fun k hk => hmem k (List.mem_cons_of_mem _ hk))
            (cphaseLSB n x t (-(Real.pi / 2 ^ (x - t))) * A),
          smul_smul]
      show _ = (xs.foldl (fun (z : ℂ) k => rungPhase t k * z) (rungPhase t x * 1)) • _
      rw [foldl_phase_seed t xs]
      congr 1
      show rungPhase t x * ladderPhaseOf t xs = ladderPhaseOf t xs * (rungPhase t x * 1)
      ring

/-- The whole target-`t` phase ladder, exactly: our rotation list denotes the repo's own
`RealDictionary.ladderFoldLSB n t` up to one explicit phase. -/
theorem denoteSeq_cpLadderRots (n t : Nat) :
    denoteSeq n (cpLadderRots n t)
      = (ladderPhaseOf t (List.range' (t + 1) (n - (t + 1)))) • ladderFoldLSB n t := by
  have h := denoteSeq_cpRung_fold n t (List.range' (t + 1) (n - (t + 1)))
    (fun k hk => by rw [List.mem_range'_1] at hk; omega) 1
  rw [Matrix.mul_one] at h
  rw [cpLadderRots, h, FormalRV.Descent.RealDictionary.ladderFoldLSB]

/-- The embedded Hadamard keeps its proved semantics (`CircuitIdentities.hGate_denote`), with
`hadSum` in the form `RealDictionary` states its right-hand sides in. -/
theorem denoteSeq_hRots (n t : Nat) (ht : t < n) :
    denoteSeq n (hRots t)
      = ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) • hadSum n t := by
  rw [hRots, denoteSeq_ofRot_map, hGate_denote n t (by omega), smul_smul]
  rfl

/-- The total global phase of one target's stage. -/
noncomputable def exactLadderPhase (n t : Nat) : ℂ :=
  ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ))
    * ladderPhaseOf t (List.range' (t + 1) (n - (t + 1)))

/-- **One target's stage, exactly.**  The rotation-level mirror of
`RealDictionary.inverse_qft_phase_ladder_dictionary`'s right-hand side, with all the scalars
collected into one phase. -/
theorem denoteSeq_exactLadderRots (n t : Nat) (ht : t < n) :
    denoteSeq n (exactLadderRots n t)
      = exactLadderPhase n t • (hadSum n t * ladderFoldLSB n t) := by
  rw [exactLadderRots, denoteSeq_append, denoteSeq_hRots n t ht, denoteSeq_cpLadderRots n t]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, exactLadderPhase]

/-! ## §4. The countdown, and the headline. -/

/-- The accumulated global phase of the countdown over targets `k−1 … 0`. -/
noncomputable def exactCountdownPhase (n : Nat) : Nat → ℂ
  | 0     => 1
  | k + 1 => exactCountdownPhase n k * exactLadderPhase n k

/-- **The countdown, exactly.**  Our rotation list for targets `k−1 … 0` denotes the repo's
own `RealDictionary.countdownLSB n k`, up to one explicit phase — no ε, no dropped rung. -/
theorem denoteSeq_exactCountdownRots (n : Nat) :
    ∀ k, k ≤ n →
      denoteSeq n (exactCountdownRots n k) = exactCountdownPhase n k • countdownLSB n k := by
  intro k
  induction k with
  | zero =>
      intro _
      show (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = _
      rw [exactCountdownPhase, FormalRV.Descent.RealDictionary.countdownLSB, one_smul]
  | succ k ih =>
      intro hk
      show denoteSeq n (exactLadderRots n k ++ exactCountdownRots n k) = _
      rw [denoteSeq_append, ih (by omega), denoteSeq_exactLadderRots n k (by omega)]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, exactCountdownPhase,
          FormalRV.Descent.RealDictionary.countdownLSB]

/-- The global phase of the whole exact inverse QFT. -/
noncomputable def exactIQFTPhase (m : Nat) : ℂ := exactCountdownPhase m m

/-- The exact inverse QFT as a rotation list denotes `RealDictionary.countdownLSB m m` — the LSB
twin of the real circuit — up to one explicit phase. -/
theorem exactIQFTRots_denote_countdownLSB (m : Nat) :
    denoteSeq m (exactIQFTRots m) = exactIQFTPhase m • countdownLSB m m :=
  denoteSeq_exactCountdownRots m m le_rfl

/-- `(√2/2)^m ≠ 0`, so dividing by it below is meaningful. -/
theorem sqrt2_half_pow_ne_zero (m : Nat) : ((Real.sqrt 2 / 2 : ℂ)) ^ m ≠ 0 := by
  refine pow_ne_zero _ ?_
  have h2 : Real.sqrt 2 ≠ 0 := by
    have hsq := Real.sq_sqrt (by norm_num : (2 : ℝ) ≥ 0)
    intro h
    rw [h] at hsq
    norm_num at hsq
  simp [h2]

theorem rungPhase_ne_zero (t k : Nat) : rungPhase t k ≠ 0 := Complex.exp_ne_zero _

theorem ladderPhaseOf_ne_zero (t : Nat) : ∀ l : List Nat, ladderPhaseOf t l ≠ 0 := by
  intro l
  induction l with
  | nil => simp [ladderPhaseOf]
  | cons x xs ih =>
      show xs.foldl (fun (z : ℂ) k => rungPhase t k * z) (rungPhase t x * 1) ≠ 0
      rw [foldl_phase_seed t xs]
      exact mul_ne_zero ih (mul_ne_zero (rungPhase_ne_zero t x) one_ne_zero)

theorem exactLadderPhase_ne_zero (n t : Nat) : exactLadderPhase n t ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (ladderPhaseOf_ne_zero t _)
  · simp
  · exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem exactCountdownPhase_ne_zero (n : Nat) : ∀ k, exactCountdownPhase n k ≠ 0 := by
  intro k
  induction k with
  | zero => show (1 : ℂ) ≠ 0; exact one_ne_zero
  | succ i ih => exact mul_ne_zero ih (exactLadderPhase_ne_zero n i)

/-- **Non-degeneracy.**  The global phase is a unit, so `exactIQFT_denote` below and its inverse
`uc_eval_QFTinv_eq_exactIQFT` are genuinely equivalent statements — the scalar cannot be hiding a
collapse to `0`. -/
theorem exactIQFTPhase_ne_zero (m : Nat) : exactIQFTPhase m ≠ 0 :=
  exactCountdownPhase_ne_zero m m

/-- `uc_eval` of the repo's shipped `BaseUCom.QFTinv` at ambient dimension `m`, in
`RealDictionary`'s closed form.  Uses the repo's own SQIRPort↔Framework bridge; nothing new. -/
theorem uc_eval_QFTinv_countdownLSB (m : Nat) (hm : 0 < m) :
    (uc_eval (BaseUCom.QFTinv m : BaseUCom m) : Square m)
      = (Real.sqrt 2 / 2 : ℂ) ^ m • (revPerm m * countdownLSB m m) := by
  show (uc_eval (@BaseUCom.real_QFTinv_layer m m : BaseUCom m) : Square m) = _
  rw [← FormalRV.SQIRPort.real_QFTinv_layer_bridge m]
  exact FormalRV.Descent.RealDictionary.real_QFTinv_layer_dictionary m hm

/-- **The headline — the exact inverse QFT, in the rotation IR, on the nose.**

`exactIQFTRots m` is a list of Pauli rotations over the depth-parametric angle alphabet — the PPM
rotation layer's own objects, denoted by the layer's own `rotOf`/`axisMat` — and its denotation is
exactly the repo's shipped inverse QFT `BaseUCom.QFTinv m`, bit-reversal-conjugated, times one
nonzero scalar.  **There is no ε and no dropped rung**: contrast every previous rotation-level
inverse QFT in this repo, which is banded and carries `LayerWeld`'s `m·2π/2^c` error budget.

The `revPerm m` is the MSB/LSB convention bridge every dictionary entry in `Descent/` carries; one
of the usual two is consumed by the circuit's own bit-reversal SWAP cascade (§B, §C).

Expressibility and semantics only.  §5 shows the angles leave Clifford+T for `m ≥ 3`; realizing
them costs magic-state synthesis, a named contract this theorem neither prices nor discharges. -/
theorem exactIQFT_denote (m : Nat) (hm : 0 < m) :
    denoteSeq m (exactIQFTRots m)
      = (exactIQFTPhase m / (Real.sqrt 2 / 2 : ℂ) ^ m)
          • (revPerm m * (uc_eval (BaseUCom.QFTinv m : BaseUCom m) : Square m)) := by
  rw [uc_eval_QFTinv_countdownLSB m hm, Matrix.mul_smul, ← Matrix.mul_assoc, revPerm_mul_self,
      Matrix.one_mul, smul_smul, div_mul_cancel₀ _ (sqrt2_half_pow_ne_zero m)]
  exact exactIQFTRots_denote_countdownLSB m

/-- **The headline, solved for the circuit.**  The shipped inverse QFT is this rotation
program (conjugated, scaled) — the direction one wants when substituting the PPM object for the
circuit inside a larger proof. -/
theorem uc_eval_QFTinv_eq_exactIQFT (m : Nat) (hm : 0 < m) :
    (uc_eval (BaseUCom.QFTinv m : BaseUCom m) : Square m)
      = ((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m)
          • (revPerm m * denoteSeq m (exactIQFTRots m)) := by
  rw [exactIQFTRots_denote_countdownLSB m, Matrix.mul_smul, smul_smul,
      div_mul_cancel₀ _ (exactIQFTPhase_ne_zero m)]
  exact uc_eval_QFTinv_countdownLSB m hm

/-! ## §5. The depth actually needed — and the synthesis price it triggers. -/

/-- Every rotation of a rung sits at exponent `d + 2`. -/
theorem mem_cpRungRots_exp {r : RotN} {d x y : Nat} (h : r ∈ cpRungRots d x y) :
    r.angle.exp = d + 2 := by
  simp only [cpRungRots, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

/-- Upper bound for one target's ladder: the deepest rung is `d = n − 1 − t`. -/
theorem magicDepth_cpLadderRots_le (n t : Nat) : magicDepth (cpLadderRots n t) ≤ n + 1 := by
  rw [magicDepth_le_iff]
  intro r hr
  rw [cpLadderRots, List.mem_flatMap] at hr
  obtain ⟨k, hk, hrk⟩ := hr
  rw [List.mem_range'_1] at hk
  rw [mem_cpRungRots_exp hrk]
  omega

theorem magicDepth_hRots (t : Nat) : magicDepth (hRots t) = 2 := rfl

/-- `1 ≤ n` is required, not decoration: at `n = 0` the target's Hadamard already sits at
exponent `2 > n + 1`, so the bound is false there. -/
theorem magicDepth_exactLadderRots_le (n t : Nat) (hn : 1 ≤ n) :
    magicDepth (exactLadderRots n t) ≤ n + 1 := by
  have h1 : magicDepth (cpLadderRots n t) ≤ n + 1 := magicDepth_cpLadderRots_le n t
  rw [exactLadderRots, magicDepth_append, magicDepth_hRots]
  omega

theorem magicDepth_exactCountdownRots_le (n : Nat) (hn : 1 ≤ n) :
    ∀ k, magicDepth (exactCountdownRots n k) ≤ n + 1 := by
  intro k
  induction k with
  | zero => show magicDepth [] ≤ n + 1; simp [magicDepth]
  | succ k ih =>
      have h1 : magicDepth (exactLadderRots n k) ≤ n + 1 := magicDepth_exactLadderRots_le n k hn
      show magicDepth (exactLadderRots n k ++ exactCountdownRots n k) ≤ n + 1
      rw [magicDepth_append]
      omega

/-- The target-`0` stage's depth is a lower bound for the whole countdown (it is the last block of
the append chain, and `magicDepth` is a `max` over appends). -/
theorem magicDepth_exactLadderRots_zero_le (n : Nat) :
    ∀ k, 1 ≤ k → magicDepth (exactLadderRots n 0) ≤ magicDepth (exactCountdownRots n k) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
      intro _
      show _ ≤ magicDepth (exactLadderRots n k ++ exactCountdownRots n k)
      rw [magicDepth_append]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · show magicDepth (exactLadderRots n 0)
            ≤ max (magicDepth (exactLadderRots n 0)) (magicDepth ([] : List RotN))
        omega
      · exact le_trans (ih hk) (le_max_right _ _)

/-- **The depth, exactly.**  For `m ≥ 2` the exact inverse QFT needs rotation depth `m + 1`:
the deepest rung is the one between wires `0` and `m−1`, at distance `d = m−1`, hence exponent
`d + 2 = m + 1`.  (Measured first at `m = 2 … 8` in §1.) -/
theorem exactIQFT_magicDepth (m : Nat) (hm : 2 ≤ m) :
    magicDepth (exactIQFTRots m) = m + 1 := by
  refine le_antisymm (magicDepth_exactCountdownRots_le m (by omega) m) ?_
  have hmem : (⟨false, ⟨(m - 1) + 2⟩, [⟨0, PKind.z⟩, ⟨m - 1, PKind.z⟩]⟩ : RotN)
      ∈ exactLadderRots m 0 := by
    rw [exactLadderRots]
    refine List.mem_append_left _ ?_
    rw [cpLadderRots, List.mem_flatMap]
    refine ⟨m - 1, ?_, ?_⟩
    · rw [List.mem_range'_1]; omega
    · show _ ∈ cpRungRots (m - 1 - 0) 0 (m - 1)
      rw [show m - 1 - 0 = m - 1 from rfl]
      simp [cpRungRots]
  have h1 : (m - 1) + 2 ≤ magicDepth (exactLadderRots m 0) := le_magicDepth_of_mem hmem
  have h2 : magicDepth (exactLadderRots m 0) ≤ magicDepth (exactIQFTRots m) :=
    magicDepth_exactLadderRots_zero_le m m (by omega)
  omega

/-- **The escape from the four-angle alphabet, sharp.**  The exact inverse QFT converts into
the repo's existing `Rot` IR **iff `m ≤ 2`**.

The `m ≥ 3` direction is what triggers the magic-state-synthesis obligation: from three wires up,
the exact ladder needs `π/2^(m+1)` with `m + 1 ≥ 4`, which no `RAngle` denotes
(`Prims.RAngle_representable_iff`).  Note this is the threshold `m ≥ 3`, matching
`Prims.QFTinv_rung_representable_iff` (a rung at distance `d` is `RAngle`-nameable iff `d ≤ 1`,
and an `m`-wire IQFT has a rung at `d = m − 1`). -/
theorem exactIQFT_in_RAngle_iff (m : Nat) (hm : 2 ≤ m) :
    magicDepth (exactIQFTRots m) ≤ 3 ↔ m ≤ 2 := by
  rw [exactIQFT_magicDepth m hm]
  omega

/-- The negative form, with the `RAngle` obstruction spelled out: for `m ≥ 3` the exact inverse
QFT contains an angle that no `RAngle` constructor denotes.  (Honest scope, as in
`Descent/RotN.lean`: this is a statement about a single angle / the `ofRot` image, not the claim
that no sequence of `Rot`s has the same denotation.) -/
theorem exactIQFT_escapes_RAngle (m : Nat) (hm : 3 ≤ m) :
    ¬ (magicDepth (exactIQFTRots m) ≤ 3) ∧ (∀ a : RAngle, a.val ≠ Real.pi / 2 ^ (m + 1)) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [exactIQFT_in_RAngle_iff m (by omega)]; omega
  · have := (FormalRV.Descent.Prims.RAngle_representable_iff (m + 1)).mp ⟨a, ha⟩
    omega

/-- **And the positive side — the escape is not universal.**  At `m = 2` the exact inverse QFT
still lives in the old four-angle IR, with the actual `List Rot` produced (not merely `isSome`),
so `exactIQFT_escapes_RAngle` is a genuine threshold rather than a statement that holds for
trivial reasons at every `m`. -/
theorem exactIQFT_two_stays_in_RAngle :
    ∃ out : List Rot, exactIQFTRots 2 = out.map ofRot ∧
      ∀ n : Nat, denoteSeq n (exactIQFTRots 2) = seqDenote n out :=
  (FormalRV.Descent.RotN.depth_le_three_iff_expressible_in_Rot (exactIQFTRots 2)).mp (by decide)

/-! ## §6. Gates. -/

#verify_clean FormalRV.Descent.ExactQFTInPPM.quarter_angle
#verify_clean FormalRV.Descent.ExactQFTInPPM.cphaseLSB_phaseC
#verify_clean FormalRV.Descent.ExactQFTInPPM.cphaseLSB_comm
#verify_clean FormalRV.Descent.ExactQFTInPPM.denoteSeq_cpRungRots
#verify_clean FormalRV.Descent.ExactQFTInPPM.cpRungRots_one_eq_csDagRots
#verify_clean FormalRV.Descent.ExactQFTInPPM.denoteSeq_cpRungRots_one
#verify_clean FormalRV.Descent.ExactQFTInPPM.foldl_phase_seed
#verify_clean FormalRV.Descent.ExactQFTInPPM.denoteSeq_cpRung_fold
#verify_clean FormalRV.Descent.ExactQFTInPPM.denoteSeq_cpLadderRots
#verify_clean FormalRV.Descent.ExactQFTInPPM.denoteSeq_hRots
#verify_clean FormalRV.Descent.ExactQFTInPPM.denoteSeq_exactLadderRots
#verify_clean FormalRV.Descent.ExactQFTInPPM.denoteSeq_exactCountdownRots
#verify_clean FormalRV.Descent.ExactQFTInPPM.exactIQFTRots_denote_countdownLSB
#verify_clean FormalRV.Descent.ExactQFTInPPM.sqrt2_half_pow_ne_zero
#verify_clean FormalRV.Descent.ExactQFTInPPM.rungPhase_ne_zero
#verify_clean FormalRV.Descent.ExactQFTInPPM.ladderPhaseOf_ne_zero
#verify_clean FormalRV.Descent.ExactQFTInPPM.exactLadderPhase_ne_zero
#verify_clean FormalRV.Descent.ExactQFTInPPM.exactCountdownPhase_ne_zero
#verify_clean FormalRV.Descent.ExactQFTInPPM.exactIQFTPhase_ne_zero
#verify_clean FormalRV.Descent.ExactQFTInPPM.uc_eval_QFTinv_countdownLSB
#verify_clean FormalRV.Descent.ExactQFTInPPM.exactIQFT_denote
#verify_clean FormalRV.Descent.ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT
#verify_clean FormalRV.Descent.ExactQFTInPPM.mem_cpRungRots_exp
#verify_clean FormalRV.Descent.ExactQFTInPPM.magicDepth_cpLadderRots_le
#verify_clean FormalRV.Descent.ExactQFTInPPM.magicDepth_hRots
#verify_clean FormalRV.Descent.ExactQFTInPPM.magicDepth_exactLadderRots_le
#verify_clean FormalRV.Descent.ExactQFTInPPM.magicDepth_exactCountdownRots_le
#verify_clean FormalRV.Descent.ExactQFTInPPM.magicDepth_exactLadderRots_zero_le
#verify_clean FormalRV.Descent.ExactQFTInPPM.exactIQFT_magicDepth
#verify_clean FormalRV.Descent.ExactQFTInPPM.exactIQFT_in_RAngle_iff
#verify_clean FormalRV.Descent.ExactQFTInPPM.exactIQFT_escapes_RAngle
#verify_clean FormalRV.Descent.ExactQFTInPPM.exactIQFT_two_stays_in_RAngle

end FormalRV.Descent.ExactQFTInPPM
