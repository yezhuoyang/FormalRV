/-
  FormalRV.QEC.SyscallStudy.Calibration
  ─────────────────────────────────────
  **HOW FAR IS THE SYSCALL MODEL FROM A VERIFIED LATTICE SURGERY?**

  The parametric compiler (`FormalRV/QEC/Parametric/`) prices a lattice-surgery merge from two
  contracts — `RoutingSpec` (routing qubits, rounds) and `PhysSpec` (checks per round, CNOT fan) —
  without ever choosing a layout.  The `SurgeryGadget` corpus
  (`FormalRV/QEC/LatticeSurgery/`, `FormalRV/QEC/Gidney21/`) contains merges whose merged code is
  written out explicitly and which pass `verify_surgery_gadget`.

  This module puts the two side by side and proves the gap in closed form.

  ## What is measured, and against what

  For a gadget `g`, the RIGOROUS cost is read off its merged code — nothing is assumed:

      physical qubits  = merged_n + (#merged_hx + #merged_hz)      (one syndrome ancilla per check)
      CNOTs per round  = total support weight of the merged checks (`CheckBlock.ops` charges one CX
                         per support element, PhysCircuit.lean:252-259)
      meas per round   = #merged_hx + #merged_hz                   (one readout per check)
      rounds           = g.tau_s

  The MODEL's cost for the same merge, at arity `k` and distance `d`, is
  `CycleModel.boardQubits k d + S.ancillaPerMerge k d`, `P.checksPerRound k d * P.cxPerCheck`,
  `P.checksPerRound k d`, and `S.roundsPerMerge d`.

  ## ⚠ Three things this module does NOT claim

  * `canonicalXSurgery` sets `ancilla_n := 1` (XSurgeryBuilder.lean:44).  EVERY seam in this repo is
    ONE qubit; `d` enters the rigorous column only through `tau_s`.  So the rigorous column is not a
    d-proportional fault-tolerant seam, and where the model charges MORE routing than the corpus
    uses, the model may be the more physical of the two.  Nothing below decides that question.
  * `verify_surgery_gadget` checks merged CSS commutation; its `targets_logical_correctly` clause is an
    identity that `canonicalXSurgery` satisfies by construction for ANY `ℓ` — including `ℓ = 0`.
    Genuineness of the measured operator is carried SEPARATELY, by `isXLogical` / `isZLogical`
    (`RotatedLogical.lean:48-56`).  §7 records exactly this, so no theorem here is read as
    certifying that the corpus measures a real logical operator.
  * Nothing here proves the model is REALISABLE.  `Adversarial.lean` already exhibits four attacks
    that survive the contract.
-/
import FormalRV.QEC.Gidney21.RotatedMerge
import FormalRV.QEC.LatticeSurgery.SurfaceShorResourceCount
import FormalRV.QEC.Parametric.CycleModel
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.SyscallStudy

open FormalRV.Framework
open FormalRV.Framework.LDPC
open FormalRV.QEC
open FormalRV.QEC.Codes.Surface
open FormalRV.QEC.Gidney21
open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.ResourceLayers
open FormalRV.QEC.Parametric.CycleModel

/-! ## §0. Weight arithmetic.

`matW` folds with an accumulator (`List.sum` is `foldr` and overflows on long lists), so the
append law needs the standard accumulator generalisation. -/

/-- Hamming weight of a row. -/
def rowW (r : BoolVec) : Nat := (r.filter id).length

/-- Total support weight of a matrix — the CNOT count of one syndrome round. -/
def matW (m : BoolMat) : Nat := (m.map rowW).foldl (· + ·) 0

theorem foldl_add_acc : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.foldl (· + ·) 0
  | [], a => by simp
  | x :: xs, a => by
      show xs.foldl (· + ·) (a + x) = a + xs.foldl (· + ·) (0 + x)
      rw [foldl_add_acc xs (a + x), foldl_add_acc xs (0 + x)]
      omega

/-- The accumulator-free sum splits over concatenation. -/
theorem foldl_add_append (a b : List Nat) :
    (a ++ b).foldl (· + ·) 0 = a.foldl (· + ·) 0 + b.foldl (· + ·) 0 := by
  induction a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.cons_append, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_acc (xs ++ b) x, foldl_add_acc xs x, ih]
      omega

theorem matW_append (a b : BoolMat) : matW (a ++ b) = matW a + matW b := by
  unfold matW
  rw [List.map_append, foldl_add_append]

theorem rowW_append (a b : BoolVec) : rowW (a ++ b) = rowW a + rowW b := by
  unfold rowW; rw [List.filter_append, List.length_append]

theorem rowW_zero_vec (n : Nat) : rowW (zero_vec n) = 0 := by
  unfold rowW zero_vec
  induction n with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.filter_cons]; simp

theorem rowW_false : rowW [false] = 0 := rfl
theorem rowW_true : rowW [true] = 1 := rfl

/-- Appending a zero column leaves every row weight alone. -/
theorem matW_pad_right (m : BoolMat) (z : BoolVec) (hz : rowW z = 0) :
    matW (m.map (fun row => row ++ z)) = matW m := by
  unfold matW
  rw [List.map_map]
  congr 1
  exact List.map_congr_left (fun r _ => by
    rw [Function.comp_apply, rowW_append, hz, Nat.add_zero])

/-- `hcat m (replicate |m| z)` is a right-pad — the shape `merged_hz` takes for a
Z-uncoupled surgery. -/
theorem hcat_replicate (m : BoolMat) (z : BoolVec) :
    hcat m (List.replicate m.length z) = m.map (fun r => r ++ z) := by
  unfold hcat
  induction m with
  | nil => rfl
  | cons r rs ih =>
      rw [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]

/-! ## §1. ★ THE MERGED CODE OF `canonicalXSurgery`, IN CLOSED FORM.

Proved for EVERY data code and EVERY target vector, so nothing below is pinned to one instance.
`canonicalXSurgery` is the builder every verified gadget in the corpus is made by
(`XSurgeryBuilder.lean:41`); the demos' hand-rolled gadgets have the same shape. -/

theorem canonicalX_merged_n (qec : QECCode) (ℓ : BoolVec) (tau b : Nat) :
    (canonicalXSurgery qec ℓ tau b).merged_n = qec.n + 1 := rfl

theorem canonicalX_merged_hx (qec : QECCode) (ℓ : BoolVec) (tau b : Nat) :
    (canonicalXSurgery qec ℓ tau b).merged_hx
      = qec.hx.map (fun r => r ++ [false]) ++ [ℓ ++ [true], zero_vec qec.n ++ [true]] := rfl

theorem canonicalX_merged_hz (qec : QECCode) (ℓ : BoolVec) (tau b : Nat) :
    (canonicalXSurgery qec ℓ tau b).merged_hz = qec.hz.map (fun r => r ++ [false]) := by
  show hcat qec.hz (List.replicate qec.hz.length [false]) ++ [] = _
  rw [List.append_nil, hcat_replicate]

/-- **CHECK COUNT.**  The merge adds exactly TWO checks to the data code's — the seam is one
ancilla qubit carrying two X-checks. -/
theorem canonicalX_check_count (qec : QECCode) (ℓ : BoolVec) (tau b : Nat) :
    (canonicalXSurgery qec ℓ tau b).merged_hx.length
        + (canonicalXSurgery qec ℓ tau b).merged_hz.length
      = qec.hx.length + qec.hz.length + 2 := by
  rw [canonicalX_merged_hx, canonicalX_merged_hz]
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

/-- **CNOT COUNT PER ROUND.**  The data code's total check weight, plus the target's weight
(the seam row `ℓ|1`), plus two for the two ancilla bits. -/
theorem canonicalX_matW (qec : QECCode) (ℓ : BoolVec) (tau b : Nat) :
    matW (canonicalXSurgery qec ℓ tau b).merged_hx
        + matW (canonicalXSurgery qec ℓ tau b).merged_hz
      = matW qec.hx + matW qec.hz + rowW ℓ + 2 := by
  rw [canonicalX_merged_hx, canonicalX_merged_hz, matW_append,
      matW_pad_right qec.hx [false] rowW_false,
      matW_pad_right qec.hz [false] rowW_false]
  have h2 : matW [ℓ ++ [true], zero_vec qec.n ++ [true]] = rowW ℓ + 2 := by
    show ((List.map rowW [ℓ ++ [true], zero_vec qec.n ++ [true]]).foldl (· + ·) 0) = _
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [rowW_append, rowW_append, rowW_zero_vec, rowW_true]
    omega
  rw [h2]
  omega

/-! ## §2. The two cost vectors.

`rigCost` reads a gadget's merged code; `mdlCost` evaluates the contracts.  Neither refers to the
other — that is what makes their disagreement informative. -/

/-- A four-component resource vector: the quantities the study compares. -/
structure Cost where
  qubits       : Nat
  cxPerRound   : Nat
  measPerRound : Nat
  rounds       : Nat
  deriving DecidableEq, Repr

/-- **COLUMN ①.**  Read off the gadget's merged code: one syndrome ancilla and one readout per
check, one CNOT per support element, `tau_s` rounds. -/
def rigCost (g : SurgeryGadget) : Cost :=
  let checks := g.merged_hx.length + g.merged_hz.length
  { qubits := g.merged_n + checks
    cxPerRound := matW g.merged_hx + matW g.merged_hz
    measPerRound := checks
    rounds := g.tau_s }

/-- **COLUMN ②.**  The syscall model's prediction for a `k`-patch merge at distance `d`.
Qubits use `CycleModel.boardQubits` — the CURRENT law; `PhysicalResource.physQubits`'s `d²` was
superseded (CycleModel.lean:43-44) but is still exported, and §8 shows what it costs. -/
def mdlCost (P : PhysSpec) (S : RoutingSpec) (k d : Nat) : Cost :=
  let c := P.checksPerRound k d
  { qubits := boardQubits k d + S.ancillaPerMerge k d
    cxPerRound := c * P.cxPerCheck
    measPerRound := c
    rounds := S.roundsPerMerge d }

/-- **COLUMN ① IN CLOSED FORM**, for every data code and target. -/
theorem rigCost_canonicalX (qec : QECCode) (ℓ : BoolVec) (tau b : Nat) :
    rigCost (canonicalXSurgery qec ℓ tau b)
      = { qubits := qec.n + 1 + (qec.hx.length + qec.hz.length + 2)
          cxPerRound := matW qec.hx + matW qec.hz + rowW ℓ + 2
          measPerRound := qec.hx.length + qec.hz.length + 2
          rounds := tau } := by
  unfold rigCost
  rw [Cost.mk.injEq]
  refine ⟨?_, canonicalX_matW qec ℓ tau b, canonicalX_check_count qec ℓ tau b, rfl⟩
  rw [canonicalX_merged_n, canonicalX_check_count]

/-! ## §3. ★ THE CALIBRATION PROFILE.

The model's `rotatedPhys` assumes a rotated `[[d², 1, d]]` patch: `d²` data qubits and `d² − 1`
stabilizers.  A comparison is only meaningful against a data code that IS one.  `PatchProfile`
names that assumption as a hypothesis instead of burying it, so every bound below carries it, and
§6's separating obligations show each clause is LOAD-BEARING.

All clauses are addition-only: `Nat` subtraction truncates, and a truncated hypothesis would make
the bounds silently true at small `d`. -/

/-- `qec` is a distance-`d` rotated surface patch and `ℓ` a distance-`d` logical string. -/
structure PatchProfile (qec : QECCode) (ℓ : BoolVec) (d : Nat) : Prop where
  /-- `d²` data qubits. -/
  hn      : qec.n = d * d
  /-- `d² − 1` stabilizer checks, stated additively. -/
  hchecks : qec.hx.length + qec.hz.length + 1 = d * d
  /-- Total check weight `4d(d−1)`, stated additively: bulk weight-4 checks, boundary weight-2. -/
  hweight : matW qec.hx + matW qec.hz + 4 * d = 4 * (d * d)
  /-- The measured logical is a boundary-to-boundary string of length `d`. -/
  hlog    : rowW ℓ = d

/-- **★ COLUMN ① UNDER THE PROFILE.**  Stated additively so no clause hides a truncation. -/
theorem rigCost_profile (qec : QECCode) (ℓ : BoolVec) (d tau b : Nat)
    (hp : PatchProfile qec ℓ d) :
    (rigCost (canonicalXSurgery qec ℓ tau b)).qubits = 2 * (d * d) + 2
      ∧ (rigCost (canonicalXSurgery qec ℓ tau b)).cxPerRound + 3 * d = 4 * (d * d) + 2
      ∧ (rigCost (canonicalXSurgery qec ℓ tau b)).measPerRound = d * d + 1
      ∧ (rigCost (canonicalXSurgery qec ℓ tau b)).rounds = tau := by
  rw [rigCost_canonicalX]
  obtain ⟨hn, hchecks, hweight, hlog⟩ := hp
  refine ⟨by simp only []; omega, by simp only []; omega, by simp only []; omega, rfl⟩

/-- **★ COLUMN ② IN CLOSED FORM** at arity 1, for the model's own instances. -/
theorem mdlCost_rotated (d : Nat) (hd : 1 ≤ d) :
    (mdlCost rotatedPhys stripRouting 1 d).qubits = 2 * (d * d) + 5 * d + 2
      ∧ (mdlCost rotatedPhys stripRouting 1 d).cxPerRound = 4 * (d * d)
      ∧ (mdlCost rotatedPhys stripRouting 1 d).measPerRound = d * d
      ∧ (mdlCost rotatedPhys stripRouting 1 d).rounds = d := by
  have h1 : 1 ≤ d * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨?_, ?_, ?_, rfl⟩
  · show 1 * (2 * (d + 1) * (d + 1)) + 1 * d = _
    have : 2 * (d + 1) * (d + 1) = 2 * (d * d) + 4 * d + 2 := by ring
    omega
  · show (1 * (d * d - 1) + 1) * 4 = _
    omega
  · show 1 * (d * d - 1) + 1 = _
    omega

/-! ## §4. ★ T1 — BOUNDED ERROR.

Three of the four components differ from the truth by an ADDITIVE `O(d)` against a `Θ(d²)` total.
The fourth — rounds — does not, and §5 shows it cannot be fixed. -/

/-- **★ T1(a) — THE ADDITIVE GAP, EXACTLY.**  Not a bound: an identity in each component.  Every
constant here is forced, so a mis-stated model would fail rather than merely loosen. -/
theorem T1_additive_gap (qec : QECCode) (ℓ : BoolVec) (d tau b : Nat)
    (hp : PatchProfile qec ℓ d) (hd : 1 ≤ d) :
    (mdlCost rotatedPhys stripRouting 1 d).qubits
        = (rigCost (canonicalXSurgery qec ℓ tau b)).qubits + 5 * d
      ∧ (mdlCost rotatedPhys stripRouting 1 d).cxPerRound + 2
        = (rigCost (canonicalXSurgery qec ℓ tau b)).cxPerRound + 3 * d
      ∧ (mdlCost rotatedPhys stripRouting 1 d).measPerRound + 1
        = (rigCost (canonicalXSurgery qec ℓ tau b)).measPerRound := by
  obtain ⟨rq, rc, rm, _⟩ := rigCost_profile qec ℓ d tau b hp
  obtain ⟨mq, mc, mm, _⟩ := mdlCost_rotated d hd
  exact ⟨by omega, by omega, by omega⟩

/-- **★ T1(b) — THE MODEL IS AN UPPER BOUND ON SPACE AND GATES, AND A LOWER BOUND ON CHECKS.**
The bias is MIXED — so "the model is a lower bound" (Adversarial.lean:129) is false, and so is
"the model is an upper bound".  Each direction is separately exhibited. -/
theorem T1_mixed_direction (qec : QECCode) (ℓ : BoolVec) (d tau b : Nat)
    (hp : PatchProfile qec ℓ d) (hd : 1 ≤ d) :
    (rigCost (canonicalXSurgery qec ℓ tau b)).qubits
        < (mdlCost rotatedPhys stripRouting 1 d).qubits
      ∧ (rigCost (canonicalXSurgery qec ℓ tau b)).cxPerRound
        ≤ (mdlCost rotatedPhys stripRouting 1 d).cxPerRound
      ∧ (mdlCost rotatedPhys stripRouting 1 d).measPerRound
        < (rigCost (canonicalXSurgery qec ℓ tau b)).measPerRound := by
  obtain ⟨rq, rc, rm, _⟩ := rigCost_profile qec ℓ d tau b hp
  obtain ⟨mq, mc, mm, _⟩ := mdlCost_rotated d hd
  exact ⟨by omega, by omega, by omega⟩

/-- **★ T1(c) — MULTIPLICATIVE BOUNDS IN CLOSED FORM.**  `α = 3` for qubits, `α = 2` for CNOTs,
`β = 1` throughout: the truth never exceeds the model in space or gates, and the model never
exceeds three times the truth. -/
theorem T1_multiplicative (qec : QECCode) (ℓ : BoolVec) (d tau b : Nat)
    (hp : PatchProfile qec ℓ d) (hd : 1 ≤ d) :
    (mdlCost rotatedPhys stripRouting 1 d).qubits
        ≤ 3 * (rigCost (canonicalXSurgery qec ℓ tau b)).qubits
      ∧ (mdlCost rotatedPhys stripRouting 1 d).cxPerRound
        ≤ 2 * (rigCost (canonicalXSurgery qec ℓ tau b)).cxPerRound := by
  obtain ⟨rq, rc, _, _⟩ := rigCost_profile qec ℓ d tau b hp
  obtain ⟨mq, mc, _, _⟩ := mdlCost_rotated d hd
  have key : 6 * d ≤ 4 * (d * d) + 4 := by
    rcases Nat.lt_or_ge d 2 with h | h
    · have hd1 : d = 1 := by omega
      subst hd1; omega
    · have h2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d h
      omega
  exact ⟨by omega, by omega⟩

/-- **★ T1(d) — THE RELATIVE ERROR VANISHES.**  For every accuracy `c`, beyond `d ≥ 3c` the
qubit gap is at most a `1/c` fraction of the true count.  This is the sense in which the syscall
model is asymptotically exact in SPACE. -/
theorem T1_relative_error_vanishes (qec : QECCode) (ℓ : BoolVec) (d tau b c : Nat)
    (hp : PatchProfile qec ℓ d) (hd : 3 * c ≤ d) (hc : 1 ≤ c) :
    c * (5 * d) ≤ (rigCost (canonicalXSurgery qec ℓ tau b)).qubits := by
  obtain ⟨rq, _, _, _⟩ := rigCost_profile qec ℓ d tau b hp
  have hcomm : c * (5 * d) = 5 * c * d := by ring
  have hstep : 5 * c * d ≤ 2 * d * d := Nat.mul_le_mul_right d (by omega)
  have hassoc : 2 * d * d = 2 * (d * d) := by ring
  omega

/-! ## §5. ★ T3 — EXACT CALIBRATION IS IMPOSSIBLE.  Three independent obstructions.

The brief asked whether tuning `checksPerRound`, `cxPerCheck` and `roundsPerMerge` can make the
model reproduce the verified corpus exactly.  It cannot, and not because the constants are
mis-chosen: each obstruction is a TYPE-LEVEL fact about the contracts. -/

/-- The least surgery-round count the verifier admits at distance `d`: `⌈2d/3⌉`. -/
def tauMin (d : Nat) : Nat := (2 * d + 2) / 3

/-- `tauMin` really is admissible — it satisfies the verifier's own criterion `3τ ≥ 2d`. -/
theorem tauMin_sufficient (d : Nat) : 2 * d ≤ 3 * tauMin d := by
  unfold tauMin; omega

/-- **★ T3(i) — NO CONTRACT-CONFORMANT `RoutingSpec` CHARGES THE ADMISSIBLE MINIMUM.**
`RoutingSpecOK.rounds_is_d` (RoutingContract.lean:58) HARD-CODES `roundsPerMerge d = d` into the
obligation bundle.  So the 3/2 over-charge in time is not a mis-tuned constant: it is required by
the contract, and any spec that fixed it would stop satisfying `RoutingSpecOK`. -/
theorem T3_no_conformant_spec_matches_min_rounds (S : RoutingSpec) (hS : RoutingSpecOK S)
    (d : Nat) (hd : 3 ≤ d) : S.roundsPerMerge d ≠ tauMin d := by
  rw [hS.rounds_is_d d]
  unfold tauMin
  omega

/-- **★ T3(ii) — `cxPerCheck : Nat` CANNOT MATCH BOTH THE CHECK COUNT AND THE CNOT COUNT**
whenever the true CNOT total is not divisible by the true check count.  `PhysSpec` charges a
UNIFORM fan per check; every real surface patch has weight-4 bulk checks and weight-2 boundary
checks, so the average is not an integer in general.  Stated over ALL `P` and `S`. -/
theorem T3_indivisible_blocks_calibration (P : PhysSpec) (S : RoutingSpec) (k d c w : Nat)
    (hdvd : ¬ (c ∣ w)) :
    ¬ ((mdlCost P S k d).measPerRound = c ∧ (mdlCost P S k d).cxPerRound = w) := by
  rintro ⟨hm, hc⟩
  refine hdvd ⟨P.cxPerCheck, ?_⟩
  rw [← hc, ← hm]
  rfl

/-- **★ T3(iii) — THE QUBIT COUNT CANNOT MATCH FOR ANY ROUTING CONTRACT.**  `boardQubits 1 d`
alone is `2(d+1)²`, which already exceeds the corpus gadget's total `2d²+2` by `4d`; routing only
adds. So no `RoutingSpec` whatsoever makes the qubit columns agree at any `d ≥ 1`. -/
theorem T3_qubits_cannot_match (S : RoutingSpec) (qec : QECCode) (ℓ : BoolVec) (d tau b : Nat)
    (hp : PatchProfile qec ℓ d) (hd : 1 ≤ d) :
    (rigCost (canonicalXSurgery qec ℓ tau b)).qubits + 4 * d
      ≤ (mdlCost rotatedPhys S 1 d).qubits := by
  obtain ⟨rq, _, _, _⟩ := rigCost_profile qec ℓ d tau b hp
  have hb : (mdlCost rotatedPhys S 1 d).qubits
      = 2 * (d * d) + 4 * d + 2 + S.ancillaPerMerge 1 d := by
    show 1 * (2 * (d + 1) * (d + 1)) + S.ancillaPerMerge 1 d = _
    have : 2 * (d + 1) * (d + 1) = 2 * (d * d) + 4 * d + 2 := by ring
    omega
  omega

/-! ## §6. ★ T5 — WHAT "PASSES THE VERIFIER" DOES NOT MEAN.

Column ① is only as good as the predicate that admits its gadgets.  This section proves that
`verify_surgery_gadget`'s fourth conjunct is a TAUTOLOGY on `canonicalXSurgery` — the builder every
verified gadget in the tree is made by — and then exhibits two accepted gadgets that measure
nothing of interest.

This is a FIFTH attack, independent of `Adversarial.lean`'s four: those attack the routing
contract, this one attacks the correctness predicate. -/

/-- Splitting a `vec_xor` whose right operand is zero on the prefix. -/
theorem vec_xor_zero_prefix : ∀ (a x y : BoolVec),
    vec_xor (a ++ x) (zero_vec a.length ++ y) = a ++ vec_xor x y
  | [], x, y => rfl
  | h :: t, x, y => by
      show (h != false) :: vec_xor (t ++ x) (zero_vec t.length ++ y) = _
      rw [vec_xor_zero_prefix t x y, Bool.bne_false]
      rfl

/-- `row_combination` skips a zero prefix of the selector: the unselected rows contribute
nothing, and the recursion lands on the tail. -/
theorem row_combination_skip_zeros : ∀ (M : BoolMat) (sel : BoolVec) (rest : BoolMat),
    row_combination (zero_vec M.length ++ sel) (M ++ rest) = row_combination sel rest
  | [], _, _ => rfl
  | _ :: rs, sel, rest => by
      show row_combination (zero_vec (rs.length + 1) ++ sel) _ = _
      rw [zero_vec, List.replicate_succ]
      exact row_combination_skip_zeros rs sel rest

/-- The seam rows XOR to the target, for ANY `ℓ` of the right length. -/
theorem seam_rows_xor (qec : QECCode) (ℓ : BoolVec) (hlen : ℓ.length = qec.n) :
    row_combination [true, true] [ℓ ++ [true], zero_vec qec.n ++ [true]] = ℓ ++ [false] := by
  have hne : ∃ z zs, zero_vec qec.n ++ [true] = z :: zs := by
    cases qec.n with
    | zero => exact ⟨true, [], rfl⟩
    | succ m => exact ⟨false, zero_vec m ++ [true], by rw [zero_vec, List.replicate_succ]; rfl⟩
  obtain ⟨z, zs, hz⟩ := hne
  show (match row_combination [true] [zero_vec qec.n ++ [true]] with
        | [] => ℓ ++ [true]
        | acc => vec_xor (ℓ ++ [true]) acc) = _
  have hr : row_combination [true] [zero_vec qec.n ++ [true]] = zero_vec qec.n ++ [true] := rfl
  rw [hr, hz]
  show vec_xor (ℓ ++ [true]) (z :: zs) = _
  rw [← hz, ← hlen, vec_xor_zero_prefix]
  rfl

/-- **★★ T5(a) — CONJUNCT 4 OF THE VERIFIER IS A TAUTOLOGY ON THIS BUILDER.**
`targets_logical_correctly` holds for EVERY target vector of the right length — including the
all-zero vector and including a stabilizer.  It therefore carries NO information about whether the
gadget measures a genuine logical operator.  Proved for all `qec`, `ℓ`, `tau`, `b`: this is not an
instance check, it is the whole builder. -/
theorem canonicalX_targets_is_vacuous (qec : QECCode) (ℓ : BoolVec) (tau b : Nat)
    (hlen : ℓ.length = qec.n) :
    (canonicalXSurgery qec ℓ tau b).targets_logical_correctly = true := by
  show decide (row_combination (zero_vec qec.hx.length ++ [true, true])
      ((canonicalXSurgery qec ℓ tau b).merged_hx) = ℓ ++ [false]) = true
  rw [canonicalX_merged_hx]
  have hm : (qec.hx.map (fun r => r ++ [false])).length = qec.hx.length := List.length_map _
  rw [← hm, row_combination_skip_zeros, seam_rows_xor qec ℓ hlen]
  exact decide_eq_true rfl

/-- **★ T5(b) — THE SEPARATING OBLIGATION.**  The tautology is not merely permissive in
principle: the all-zero target — a gadget that measures the IDENTITY — passes, and is provably
NOT an X-logical of the code.  This is the case that would have to fail if conjunct 4 carried
its advertised meaning. -/
theorem verifier_accepts_identity_merge :
    SurgeryGadget.verify_surgery_gadget
        (canonicalXSurgery ((rotatedSurface 3).toQECCode 1 3) (zero_vec 9) 2 12) = true := by
  decide

theorem identity_target_is_not_logical : isXLogical 3 (zero_vec 9) = false := by decide

/-- **★ T5(c) — AND A STABILIZER PASSES TOO.**  Measuring a stabilizer is a no-op on the code
space, yet the verifier accepts it and it is not a logical operator either. -/
theorem verifier_accepts_stabilizer_merge :
    SurgeryGadget.verify_surgery_gadget
        (canonicalXSurgery ((rotatedSurface 3).toQECCode 1 3)
          ((rotatedSurface 3).hx.headD (zero_vec 9)) 2 12) = true := by
  decide

theorem stabilizer_target_is_not_logical :
    isXLogical 3 ((rotatedSurface 3).hx.headD (zero_vec 9)) = false := by decide

/-- **★ T5(d) — GENUINENESS IS STRICTLY EXTRA INFORMATION.**  The genuine `logicalX 3` passes both
the verifier AND `isXLogical`; the identity passes only the verifier.  So `isXLogical` separates
gadgets the verifier cannot, which is exactly why it must be carried alongside. -/
theorem genuineness_is_extra :
    (isXLogical 3 (logicalX 3) = true ∧ isXLogical 3 (zero_vec 9) = false)
      ∧ SurgeryGadget.verify_surgery_gadget (rotatedXMerge 3 2 12) = true
      ∧ SurgeryGadget.verify_surgery_gadget
          (canonicalXSurgery ((rotatedSurface 3).toQECCode 1 3) (zero_vec 9) 2 12) = true :=
  ⟨⟨logicalX3_valid, identity_target_is_not_logical⟩,
   rotatedXMerge3_verifies, verifier_accepts_identity_merge⟩

/-! ## §7. ★ THE BRIDGE TO THE REPO'S OWN COLUMN-① COUNTERS.

`SurfaceShorResourceCount` already defines `surgeryPhysQubits` / `surgeryCNOTs` /
`surgeryMeasPerRound` / `surgeryRounds`, and `ExtractionCount` proves the CNOT and measurement
counters equal to independent walks over the EMITTED physical circuit
(`cxCountC_extractionRound`, `measCountC_extractionRound`).  Proving `rigCost` equal to them makes
this study's column ① the repo's column ①, not a second opinion. -/

theorem rigCost_qubits_bridge (g : SurgeryGadget) :
    (rigCost g).qubits = FormalRV.LatticeSurgery.SurfaceShorResourceCount.surgeryPhysQubits g := by
  show g.merged_n + (g.merged_hx.length + g.merged_hz.length)
      = g.merged_n + g.merged_hx.length + g.merged_hz.length
  omega

theorem rigCost_meas_bridge (g : SurgeryGadget) :
    (rigCost g).measPerRound
      = FormalRV.LatticeSurgery.SurfaceShorResourceCount.surgeryMeasPerRound g := rfl

theorem rigCost_cx_bridge (g : SurgeryGadget) :
    (rigCost g).cxPerRound
      = FormalRV.LatticeSurgery.SurfaceShorResourceCount.surgeryCNOTs g := rfl

theorem rigCost_rounds_bridge (g : SurgeryGadget) :
    (rigCost g).rounds = FormalRV.LatticeSurgery.SurfaceShorResourceCount.surgeryRounds g := rfl

/-! ## §8. ★ THE PROFILE, DISCHARGED AT d = 3, 5, 7.

Each clause is a closed numeric fact about a concrete code, so `decide` is appropriate (the house
rule forbids `decide` on a theorem that BINDS a parameter; these bind none).  ⚠ These are the only
distances at which the profile is established — `RotatedSurface.lean` proves its check-count
formula only at d ∈ {3, 27}, so the closed forms above are DISCHARGED at 3, 5, 7 and MODELLED
elsewhere. -/

set_option maxRecDepth 40000 in
theorem profile_d3 : PatchProfile ((rotatedSurface 3).toQECCode 1 3) (logicalX 3) 3 :=
  ⟨by decide, by decide, by decide, by decide⟩

set_option maxRecDepth 40000 in
theorem profile_d5 : PatchProfile ((rotatedSurface 5).toQECCode 1 5) (logicalX 5) 5 :=
  ⟨by decide, by decide, by decide, by decide⟩

set_option maxRecDepth 40000 in
theorem profile_d7 : PatchProfile ((rotatedSurface 7).toQECCode 1 7) (logicalX 7) 7 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! ## §9. ★ T2 — REALISABILITY, WITH GENUINENESS.

A gadget that passes the verifier AND measures a genuine logical operator AND whose cost obeys the
T1 bounds.  §6 showed the first conjunct alone is worthless, so the second is carried explicitly.

⚠ The corpus proves `logicalX5_valid` / `logicalX7_valid` by `native_decide`
(`RotatedLogical.lean:62-65`), which is NOT kernel-checked and would fail `#verify_clean`.  The
kernel-`decide` versions below are proved here so this study's chain is axiom-clean throughout. -/

set_option maxRecDepth 40000 in
theorem logicalX5_valid_kernel : isXLogical 5 (logicalX 5) = true := by decide

set_option maxRecDepth 40000 in
theorem logicalX7_valid_kernel : isXLogical 7 (logicalX 7) = true := by decide

set_option maxRecDepth 40000 in
theorem rotatedXMerge5_verifies_kernel :
    SurgeryGadget.verify_surgery_gadget (rotatedXMerge 5 4 12) = true := by decide

set_option maxRecDepth 40000 in
theorem rotatedXMerge7_verifies_kernel :
    SurgeryGadget.verify_surgery_gadget (rotatedXMerge 7 5 12) = true := by decide

/-- **★ T2 — THE MODEL DESCRIBES A MACHINE THAT EXISTS.**  At d = 3, 5, 7 there is a lattice
surgery that passes the structural verifier, measures a GENUINE logical X̄, and runs the minimum
admissible number of rounds.  Every conjunct is kernel-checked. -/
theorem T2_realisable :
    (SurgeryGadget.verify_surgery_gadget (rotatedXMerge 3 (tauMin 3) 12) = true
      ∧ isXLogical 3 (logicalX 3) = true)
    ∧ (SurgeryGadget.verify_surgery_gadget (rotatedXMerge 5 (tauMin 5) 12) = true
      ∧ isXLogical 5 (logicalX 5) = true)
    ∧ (SurgeryGadget.verify_surgery_gadget (rotatedXMerge 7 (tauMin 7) 12) = true
      ∧ isXLogical 7 (logicalX 7) = true) :=
  ⟨⟨rotatedXMerge3_verifies, logicalX3_valid⟩,
   ⟨rotatedXMerge5_verifies_kernel, logicalX5_valid_kernel⟩,
   ⟨rotatedXMerge7_verifies_kernel, logicalX7_valid_kernel⟩⟩

/-! ## §10. ★ T4 — MONOTONICITY AND RATE. -/

/-- The model's check count is monotone in the distance. -/
theorem T4_mdl_mono_d (k d₁ d₂ : Nat) (h : d₁ ≤ d₂) :
    (mdlCost rotatedPhys stripRouting k d₁).measPerRound
      ≤ (mdlCost rotatedPhys stripRouting k d₂).measPerRound := by
  show k * (d₁ * d₁ - 1) + 1 ≤ k * (d₂ * d₂ - 1) + 1
  have : d₁ * d₁ ≤ d₂ * d₂ := Nat.mul_le_mul h h
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) 1

/-- ...and in the merge arity. -/
theorem T4_mdl_mono_k (k₁ k₂ d : Nat) (h : k₁ ≤ k₂) :
    (mdlCost rotatedPhys stripRouting k₁ d).measPerRound
      ≤ (mdlCost rotatedPhys stripRouting k₂ d).measPerRound :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 1

/-- **★ T4 — SAME ASYMPTOTIC RATE, TO WITHIN ONE CHECK.**  The model and the truth differ by
exactly one measurement per round at every distance, so they are not merely the same order — they
are the same function up to an additive constant. -/
theorem T4_same_rate (qec : QECCode) (ℓ : BoolVec) (d tau b : Nat)
    (hp : PatchProfile qec ℓ d) (hd : 1 ≤ d) :
    (rigCost (canonicalXSurgery qec ℓ tau b)).measPerRound
      = (mdlCost rotatedPhys stripRouting 1 d).measPerRound + 1 := by
  obtain ⟨_, _, rm, _⟩ := rigCost_profile qec ℓ d tau b hp
  obtain ⟨_, _, mm, _⟩ := mdlCost_rotated d hd
  omega

/-! ## §11. ★ SEPARATING OBLIGATIONS.

`#verify_clean` checks axioms, not aboutness.  Each theorem below would FAIL if the subject were
swapped, which is what makes §4's bounds claims about lattice surgery rather than arithmetic. -/

/-- **★ THE PROFILE IS LOAD-BEARING.**  Applied to the UNROTATED `surfaceHGP 3` gadget — which
does not satisfy `PatchProfile` — T4's identity is false by 4 measurements.  This is the
apples-to-oranges trap made concrete: the same theorem, the wrong code family, the wrong answer. -/
theorem profile_is_load_bearing :
    (mdlCost rotatedPhys stripRouting 1 3).measPerRound + 1
      ≠ (rigCost FormalRV.LatticeSurgery.SurgeryDemoSurface.surface3_x_surgery).measPerRound := by
  decide

/-- ...and the two code families genuinely differ in size at the same nominal distance: the
unrotated patch carries 13 data qubits where the rotated one carries 9. -/
theorem code_families_differ :
    ((rotatedSurface 3).toQECCode 1 3).n = 9
      ∧ FormalRV.LatticeSurgery.SurgeryDemoSurface.surface3_x_surgery.data_code.n = 13 :=
  ⟨by decide, by decide⟩

/-- **★ THE COST READS THE GADGET.**  Two verified gadgets at different distances get different
numbers — a tally that ignored its argument would fail this. -/
theorem cost_reads_the_gadget :
    (rigCost (rotatedXMerge 3 2 12)).measPerRound
      ≠ (rigCost (rotatedXMerge 5 4 12)).measPerRound := by
  decide

/-- **★ THE ROUND GAP IS FAMILY-SCOPED, NOT UNIVERSAL.**  `mergeGadget` sets `tau_s := d`
(MagicMerge.lean:80), so for THAT builder the model's round charge is EXACT and the gap is zero.
The 3/2 over-charge is a fact about builders that choose the admissible minimum, not about the
model in general.  Stating it unscoped would be an overclaim. -/
theorem round_gap_is_family_scoped (blocks : List CodeBlock)
    (supp : BoolVec) (d bound : Nat) :
    (FormalRV.QEC.LogicalLayout.mergeGadget blocks supp d bound).tau_s
      = stripRouting.roundsPerMerge d := rfl

/-- ...whereas on the corpus family the ratio is `d / ⌈2d/3⌉`, which is 3/2 only when `3 ∣ d`. -/
theorem round_ratio_varies :
    tauMin 3 = 2 ∧ tauMin 5 = 4 ∧ tauMin 7 = 5 ∧ tauMin 9 = 6 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §12. THE GATE. -/

#verify_clean matW_append
#verify_clean matW_pad_right
#verify_clean hcat_replicate
#verify_clean canonicalX_merged_n
#verify_clean canonicalX_merged_hx
#verify_clean canonicalX_merged_hz
#verify_clean canonicalX_check_count
#verify_clean canonicalX_matW
#verify_clean rigCost_canonicalX
#verify_clean rigCost_profile
#verify_clean mdlCost_rotated
#verify_clean T1_additive_gap
#verify_clean T1_mixed_direction
#verify_clean T1_multiplicative
#verify_clean T1_relative_error_vanishes
#verify_clean tauMin_sufficient
#verify_clean T3_no_conformant_spec_matches_min_rounds
#verify_clean T3_indivisible_blocks_calibration
#verify_clean T3_qubits_cannot_match
#verify_clean vec_xor_zero_prefix
#verify_clean row_combination_skip_zeros
#verify_clean seam_rows_xor
#verify_clean canonicalX_targets_is_vacuous
#verify_clean verifier_accepts_identity_merge
#verify_clean identity_target_is_not_logical
#verify_clean verifier_accepts_stabilizer_merge
#verify_clean stabilizer_target_is_not_logical
#verify_clean genuineness_is_extra
#verify_clean rigCost_qubits_bridge
#verify_clean rigCost_meas_bridge
#verify_clean rigCost_cx_bridge
#verify_clean rigCost_rounds_bridge
#verify_clean profile_d3
#verify_clean profile_d5
#verify_clean profile_d7
#verify_clean logicalX5_valid_kernel
#verify_clean logicalX7_valid_kernel
#verify_clean rotatedXMerge5_verifies_kernel
#verify_clean rotatedXMerge7_verifies_kernel
#verify_clean T2_realisable
#verify_clean T4_mdl_mono_d
#verify_clean T4_mdl_mono_k
#verify_clean T4_same_rate
#verify_clean profile_is_load_bearing
#verify_clean code_families_differ
#verify_clean cost_reads_the_gadget
#verify_clean round_gap_is_family_scoped
#verify_clean round_ratio_varies

end FormalRV.QEC.SyscallStudy
