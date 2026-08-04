/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability
  ═════════════════════════════════════════════════════════════════
  ★★★★★★ **M13 — THE BAND NUMBER BECOMES A PROBABILITY.**

  `DensityMat dim := Square dim` and `Superoperator dim := DensityMat dim → DensityMat dim` carry
  NO trace, NO hermiticity and NO positivity (`Core/DensitySem.lean:17-25`).  So

      progBandDist c lo k hfit rho : Fin (2 ^ k) → ℝ

  is a REAL-VALUED function and nothing more: `rho = 0` makes every program that lowers realise the
  all-zero "distribution" (`PinnedSeam` §7), and an out-of-range wire makes the channel the ZERO MAP
  while `lowers` still passes (`PinnedSeam` §8).  Until this module every band statement in the
  ideal-QFT column was about an unnormalised quantity.

  ## WHAT IS PROVED HERE

  1. **The input state is a RECORD, not a parameter.**  `GenuineState D` carries `PosSemidef` and
     `trace = 1` as FIELDS; `rho ≠ 0` is then a THEOREM (`GenuineState.rho_ne_zero`), not a fourth
     field one could forget.  `GenuineState D` is INHABITED at every `D` (`zeroKetState`), so the
     record is not a way of assuming the conclusion.
  2. **`wireOK ⇒ ComOK ⇒ trace preservation`**, instantiated at the ideal program's lowering.
     Nothing is rebuilt: `CircBaseComCPTP.toBaseCom_comOK` / `toBaseCom_trace_preserving` and
     `BaseComCPTP.c_eval_trace_preserving` / `c_eval_psd_preserving` do all the work.
  3. **The band read is a PROBABILITY DISTRIBUTION — `∑ = 1` EXACTLY, not `≤ 1`.**  The exactness
     comes from `BandMarginal.partialMeasDensityAt_sum_eq_trace` (the band decomposition is a
     bijection) composed with trace preservation.  Each value additionally satisfies `0 ≤ P x ≤ 1`.
  4. **The `901 ≤ dim` bound is PROVED, not assumed.**  `wireOK` at the shipped variable
     environment FORCES `900 < dim`, because the shipped program's 4th spine factor is the bare
     `Circ.X (v "ctrl")` and `idealEnvG` binds `ctrl = 900`.  ⇒ the number `901` that
     `PinnedSeam.IdealBandSeam` carries as a hand-written conjunct is a CONSEQUENCE of the wire
     condition here, not a prover-chosen constant.
  5. **`wireOK` is MONOTONE in `dim`** (`wireOK_mono`), so the residue is ONE dimension's worth of
     work: `wireOK_at_901_suffices` turns a proof at the tight width `901` into §5's hypothesis at
     every `dim ≥ 901`, and §4 shows no smaller width can satisfy it.
  6. **The column's own obligation now carries the probability.**
     `shipped_seam_distribution_is_a_probability` delivers `PinnedSeam.IdealBandSeam` at the shipped
     instantiation TOGETHER with `IsBandProbability` on the distribution it pins — with both of that
     obligation's hand-written guards (`901 ≤ D`, `rho ≠ 0`) derived rather than assumed.

  ## ⚠⚠ THE RESIDUE, NAMED PRECISELY — read before quoting anything below

  **`wireOK dim 0 (idealProgAt idealEnvG arrs 60000) idealEnvG arrs` is NOT proved.**  It is carried
  as an explicit hypothesis everywhere it is used.  Two facts about that hypothesis are proved, so it
  is not a blank cheque:

  * it is NECESSARY-condition-checked — it implies `901 ≤ dim` (§4), so anyone supplying it at a
    smaller dimension is refuted rather than believed;
  * the theorem it feeds is NON-VACUOUS — §6.4 exhibits a program, at the SHIPPED dimension `901`,
    on the SHIPPED record band `[500, 506)`, with a gate on the SHIPPED control wire `900`, for
    which every hypothesis is discharged by `rfl`/`omega` and the conclusion `∑ P = 1` holds;
  * and it is a FINITE obligation — `wireOK_at_901_suffices` (§4.3) shows one proof at `dim = 901`
    covers every larger device, so nobody has to attack a `∀ dim` family.

  What is NOT available is a machine-checked `wireOK` for the whole 901-wire instantiated program.
  `GE2021/FullProgram/Layout.lean:30-38` measures the wall: `Circ.wires` / `Circ.wireBound` over the
  instantiated program hits `maxHeartbeats` and `deep recursion detected`, and `wireOK`'s `forRange`
  arms are `∀ k, k < … → …` — a Prop, so no evaluation closes them either.  Closing it needs a
  structural `wireOK`-of-`forRange` lemma per gadget, which is a separate increment.  It is left
  OPEN rather than papered over.

  ⚠ **THE RESIDUE IS UNPROVED, NOT REFUTED — and the distinction is stated with its evidence.**
  `wireOK` has two kinds of clause: device bounds (`off + q.eval < dim`) and DISTINCTNESS
  (`a.eval ≠ b.eval` on `CX`/`CCX`/`ctrl-Rz`).  For the FROZEN arm both are checked by the shipped
  evaluator — `GE2021Paper.lean:1412` asserts `(aliasingInstrs …).isEmpty` and `:1419` asserts
  `wireBound = 901`, which is exactly the `901 ≤ dim` §4 proves, so the bound is TIGHT and not merely
  a lower bound.  ⚠ Those are `#guard`s: the untrusted evaluator, no declaration, invisible to
  `#verify_clean` — and they are run on `ge2021FullShorInst`, NOT on the ideal program.  The ideal
  program's new coherent read (`Circ.cphase` ⇒ the `ctrl (.Rz …)` arm) is precisely the part they do
  not cover.  So: no evidence that `wireOK` fails, no proof that it holds, and the one place it could
  fail is named.

  ⚠ AND THIS IS NOT CORRECTNESS.  "The band read is a probability distribution" says the numbers are
  a distribution.  It says nothing about WHICH distribution, and in particular nothing about what the
  program computes.  That is `realizes`, and it is open here exactly as everywhere else in the column.

  ⚠ NOT "CPTP" either: complete positivity is proved nowhere in this repo (`BaseComCPTP`'s header).
  Say "positivity-preserving and trace-preserving".

  ## PRIOR ART CONSUMED (nothing re-derived)

  * `CircBaseComCPTP.wireOK` (`:64`), `toBaseCom_comOK` (`:100`), `toBaseCom_trace_preserving` (`:224`)
  * `BaseComCPTP.ComOK` (`:82`), `c_eval_trace_preserving` (`:96`), `c_eval_psd_preserving` (`:138`)
  * `BaseComPositivity.c_eval_posSemidef` (`:85`), `partialMeasDensityAt_c_eval_nonneg` (`:117`),
    `partialMeasDensityAt_c_eval_le_trace` (`:127`)
  * `BandMarginal.partialMeasDensityAt_sum_eq_trace` (`:301`) — the total-mass identity
  * `GE2021RecordBandSeam.progBandDist` (`:70`) — the band observable itself
  * `Semantics.idealEnvLive_hlib` / `idealQFT_lowerReadyUC` / `idealQFT_hcall_is_satisfiable` /
    `idealQFT_live_instantiation_lowers`; `CircBaseComBridge.lowerReady_of_lowerReadyUC` /
    `lowerReadyUC_instantiate`
  * `pad_u_ill_typed` (`Core/UnitarySem/GateMatricesAndPadding.lean:265`), `BaseCom.c_eval_zero`
    (`Core/DensitySem.lean:536`)

  ⚠ TWO LOCAL RESTATEMENTS, declared: `instantiate_seq_exists` and `instantiate_X_eval` are
  `BandSeamOps.instantiate_seq` / `instantiate_X` (the second with the evaluation equation added,
  which the import does not carry and which §4 needs).  `BandSeamOps` could NOT be imported at the
  time of writing: its `SignedLoweringCert` dependency reported "imports are out of date" — the same
  situation `BandSeamOps` itself documents about `PhysFactorScope.seq_lower_inv`.  RE-POINT onto
  `BandSeamOps` and delete §4.1 once that chain rebuilds.  The spine lemma is likewise
  `BandSeamOps.ideal_program_spine_names_the_ctrl_X`, restated by `rfl` for the same reason.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComCPTP
import FormalRV.Shor.ProgramAdapters.BaseComPositivity
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK)
open FormalRV.Shor.ProgramAdapters.CircBaseComCPTP
  (wireOK toBaseCom_comOK toBaseCom_trace_preserving)
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
  (lowerReady lowerReady_of_lowerReadyUC lowerReadyUC_instantiate)
open FormalRV.Shor.ProgramAdapters.BaseComPositivity
  (c_eval_posSemidef partialMeasDensityAt_c_eval_nonneg partialMeasDensityAt_c_eval_le_trace)
open FormalRV.Shor.ProgramAdapters.BandMarginal
  (partialMeasDensityAt partialMeasDensityAt_sum_eq_trace)
open FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam (progBandDist)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd (idealProgAt)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics
  (idealEnvLive idealEnvLive_hlib idealQFT_lowerReadyUC idealQFT_hcall_is_satisfiable
   idealQFT_live_instantiation_lowers)
open FormalRV.Shor.Program.GE2021IdealQFT (ge2021IdealQFTFullShor idealEnvG)
open FormalRV.Shor.Program.GidneyPrograms (arrs)

set_option autoImplicit false

noncomputable section

open scoped ComplexOrder

/-! ## §1. THE INPUT STATE, AS A RECORD

`DensityMat D` is a bare matrix type.  Every condition a Born argument needs of the input is a FIELD
here, so a consumer cannot instantiate the statement at a non-state and cannot forget one of them. -/

/-- **★★★★★★ A GENUINE INPUT STATE.**

Positive semidefinite and unit trace, as FIELDS.  `rho ≠ 0` is a consequence (§1.1), not a fourth
field — stating it as a field would have been the weaker choice, since `rho ≠ 0` alone permits
`trace = 0` matrices and hence a band read that sums to `0`. -/
structure GenuineState (D : Nat) where
  /-- The density matrix itself. -/
  rho : DensityMat D
  /-- It is positive semidefinite — this is what makes every band value `≥ 0`. -/
  psd : rho.PosSemidef
  /-- It has unit trace — this is what makes the band values sum to exactly `1`. -/
  unitTrace : Matrix.trace rho = 1

/-- ★★★★★ **A GENUINE STATE IS NONZERO** — so the `rho ≠ 0` conjunct that
`PinnedSeam.IdealBandSeam` / `BandSeamOps.ProgBandSeam` carry by hand is DERIVABLE here, not an extra
assumption.  ⇒ §1's record strictly subsumes that guard. -/
theorem GenuineState.rho_ne_zero {D : Nat} (s : GenuineState D) : s.rho ≠ 0 := by
  intro h
  have h1 : (1 : ℂ) = 0 := by rw [← s.unitTrace, h, Matrix.trace_zero]
  exact one_ne_zero h1

/-! ### §1.1 — the record is INHABITED, at every width

A record whose fields were jointly unsatisfiable would make every theorem below vacuous.  The
computational-basis state `|0⟩⟨0|` inhabits it at every `D`. -/

/-- The computational-basis column vector `|0⟩` at width `D`.  The index is written as an explicit
`Fin` literal rather than `0` so that no `NeZero (2 ^ D)` instance is needed. -/
def zeroKet (D : Nat) : Matrix (Fin (2 ^ D)) (Fin 1) ℂ :=
  fun i _ => if i = ⟨0, Nat.two_pow_pos D⟩ then 1 else 0

/-- The pure state `|0⟩⟨0|` at width `D`. -/
def zeroKetRho (D : Nat) : DensityMat D := zeroKet D * (zeroKet D).conjTranspose

/-- `|0⟩⟨0|` is positive semidefinite — `Matrix.posSemidef_self_mul_conjTranspose`, no computation. -/
theorem zeroKetRho_psd (D : Nat) : (zeroKetRho D).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (zeroKet D)

/-- …and has unit trace.  The sum is collapsed by `Finset.sum_eq_single`, symbolically — nothing
enumerates `Fin (2 ^ D)`, so this holds at `D = 901` as cheaply as at `D = 1`. -/
theorem zeroKetRho_trace (D : Nat) : Matrix.trace (zeroKetRho D) = 1 := by
  classical
  have hx : ∀ i : Fin (2 ^ D), (zeroKetRho D) i i
      = (if i = ⟨0, Nat.two_pow_pos D⟩ then 1 else 0) := by
    intro i
    show (∑ j : Fin 1, zeroKet D i j * (zeroKet D).conjTranspose j i) = _
    simp only [zeroKet, Matrix.conjTranspose_apply, Finset.univ_unique, Finset.sum_singleton]
    split_ifs <;> simp
  show (∑ i : Fin (2 ^ D), (zeroKetRho D) i i) = 1
  rw [Finset.sum_congr rfl (fun i _ => hx i),
    Finset.sum_eq_single_of_mem (⟨0, Nat.two_pow_pos D⟩ : Fin (2 ^ D)) (Finset.mem_univ _)
      (fun b _ hb => by rw [if_neg hb])]
  simp

/-- **★★★★★ `GenuineState D` IS INHABITED AT EVERY WIDTH.**  ⇒ nothing below is vacuous through an
unsatisfiable input record. -/
def zeroKetState (D : Nat) : GenuineState D :=
  ⟨zeroKetRho D, zeroKetRho_psd D, zeroKetRho_trace D⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.GenuineState.rho_ne_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.zeroKetRho_psd
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.zeroKetRho_trace

/-! ## §2. THE BAND READ IS A PROBABILITY DISTRIBUTION — the general theorem

Stated on an arbitrary `Circ` so both papers' columns consume it unchanged; §4 instantiates it at the
shipped ideal program. -/

/-- The property being proved: non-negative, and summing to exactly `1`. -/
def IsBandProbability {k : Nat} (P : Fin (2 ^ k) → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ (∑ x : Fin (2 ^ k), P x) = 1

/-- ★★★★★ **NON-NEGATIVITY — NO WIRE CONDITION AT ALL.**

`c_eval_psd_preserving` needs no `ComOK`, so the positivity half of the band read holds at EVERY
lowered channel and every genuine input, whatever the layout.  Recorded separately from §2.2 so the
asymmetry is visible: only the NORMALIZATION half spends the wire condition. -/
theorem bandDist_nonneg {D : Nat} (c : BaseCom D) (lo k : Nat) (hfit : lo + k ≤ D)
    (s : GenuineState D) (x : Fin (2 ^ k)) :
    0 ≤ progBandDist c lo k hfit s.rho x :=
  partialMeasDensityAt_c_eval_nonneg lo k hfit x c s.rho s.psd

/-- ★★★★★ **THE CHANNEL PRESERVES POSITIVITY** — the output really is a state-shaped matrix. -/
theorem output_psd {D : Nat} (c : BaseCom D) (s : GenuineState D) :
    (c_eval c s.rho).PosSemidef :=
  c_eval_posSemidef c s.rho s.psd

/-- ★★★★★★ **THE CHANNEL PRESERVES TRACE, AT A LOWERED `Circ`.**

`wireOK` is spent HERE and only here.  `toBaseCom_comOK` turns the wire condition into `ComOK`, and
`BaseComCPTP` turns `ComOK` into trace preservation. -/
theorem lowered_trace_eq_one {D : Nat} (cc : Circ) (hlr : lowerReady cc = true)
    (env : VarEnv) (aenv : ArrEnv) (hw : wireOK D 0 cc env aenv)
    (C : BaseCom D) (hC : cc.toBaseCom aenv D env 0 = some C) (s : GenuineState D) :
    Matrix.trace (c_eval C s.rho) = 1 := by
  rw [toBaseCom_trace_preserving D aenv cc hlr env 0 hw C hC s.rho, s.unitTrace]

/-- …and the `ComOK` step on its own, for a consumer that wants the channel property rather than the
number. -/
theorem lowered_comOK {D : Nat} (cc : Circ) (hlr : lowerReady cc = true)
    (env : VarEnv) (aenv : ArrEnv) (hw : wireOK D 0 cc env aenv)
    (C : BaseCom D) (hC : cc.toBaseCom aenv D env 0 = some C) : ComOK C :=
  toBaseCom_comOK D aenv cc hlr env 0 hw C hC

/-- ★★★★★★ **THE BAND SUMS TO EXACTLY `1`** — not `≤ 1`.

Two exact facts compose: `partialMeasDensityAt_sum_eq_trace` (the band decomposition is a BIJECTION,
so the marginal partitions the diagonal and no mass is lost) and trace preservation.  Stated as an
equality deliberately — the weaker `∑ ≤ 1` would be true of a lossy read and would not distinguish
one. -/
theorem bandDist_sum_eq_one {D : Nat} (cc : Circ) (hlr : lowerReady cc = true)
    (env : VarEnv) (aenv : ArrEnv) (hw : wireOK D 0 cc env aenv)
    (C : BaseCom D) (hC : cc.toBaseCom aenv D env 0 = some C)
    (lo k : Nat) (hfit : lo + k ≤ D) (s : GenuineState D) :
    (∑ x : Fin (2 ^ k), progBandDist C lo k hfit s.rho x) = 1 := by
  have hsum : (∑ x : Fin (2 ^ k), progBandDist C lo k hfit s.rho x)
      = (Matrix.trace (c_eval C s.rho)).re :=
    partialMeasDensityAt_sum_eq_trace D lo k hfit (c_eval C s.rho)
  rw [hsum, lowered_trace_eq_one cc hlr env aenv hw C hC s]
  simp

/-- …hence every individual band value is at most `1`. -/
theorem bandDist_le_one {D : Nat} (cc : Circ) (hlr : lowerReady cc = true)
    (env : VarEnv) (aenv : ArrEnv) (hw : wireOK D 0 cc env aenv)
    (C : BaseCom D) (hC : cc.toBaseCom aenv D env 0 = some C)
    (lo k : Nat) (hfit : lo + k ≤ D) (s : GenuineState D) (x : Fin (2 ^ k)) :
    progBandDist C lo k hfit s.rho x ≤ 1 := by
  have h := partialMeasDensityAt_c_eval_le_trace lo k hfit x C s.rho s.psd
  rw [lowered_trace_eq_one cc hlr env aenv hw C hC s] at h
  simpa using h

/-- ★★★★★★ **THE HEADLINE, PACKAGED.**  For any program the lowering accepts, at any layout meeting
its wire conditions, on any genuine input state, the band read IS a probability distribution. -/
theorem bandDist_is_a_probability {D : Nat} (cc : Circ) (hlr : lowerReady cc = true)
    (env : VarEnv) (aenv : ArrEnv) (hw : wireOK D 0 cc env aenv)
    (C : BaseCom D) (hC : cc.toBaseCom aenv D env 0 = some C)
    (lo k : Nat) (hfit : lo + k ≤ D) (s : GenuineState D) :
    IsBandProbability (progBandDist C lo k hfit s.rho) :=
  ⟨fun x => bandDist_nonneg C lo k hfit s x,
   bandDist_sum_eq_one cc hlr env aenv hw C hC lo k hfit s⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.bandDist_nonneg
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.output_psd
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.lowered_comOK
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.lowered_trace_eq_one
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.bandDist_sum_eq_one
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.bandDist_le_one
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.bandDist_is_a_probability

/-! ## §3. THE SHIPPED IDEAL PROGRAM'S CHANNEL, AS A NAMED OBJECT

Mirrors `Seam/FrozenChannelSeam.ge2021FrozenChannel` for the frozen arm: `Option.get` off the
discharged `lowers`, so `toBaseCom!`'s `.getD Com.cskip` trap never enters the vocabulary. -/

/-- The shipped instantiation: the ideal-QFT program in the LIVE gadget environment, at the fuel and
environments `Semantics.idealQFT_hcall_is_satisfiable` is checked at. -/
def idealShipped : Circ := idealProgAt idealEnvG arrs 60000

/-- **★★★★★ THE SHIPPED IDEAL-QFT PROGRAM'S DENSITY CHANNEL.**  Total, because
`Semantics.idealQFT_live_instantiation_lowers` discharges `lowers` at every `dim`. -/
def idealShippedChannel (dim : Nat) : BaseCom dim :=
  (idealShipped.toBaseCom arrs dim idealEnvG 0).get (idealQFT_live_instantiation_lowers dim 0)

/-- **The channel IS the lowering.** -/
theorem idealShippedChannel_spec (dim : Nat) :
    idealShipped.toBaseCom arrs dim idealEnvG 0 = some (idealShippedChannel dim) :=
  (Option.some_get (idealQFT_live_instantiation_lowers dim 0)).symm

/-- ★★★★★ **THE SHIPPED INSTANTIATION IS `lowerReady`.**  Assembled from the three existing
`Semantics` facts through `CircBaseComBridge`; nothing is evaluated here. -/
theorem idealShipped_lowerReady : lowerReady idealShipped = true :=
  lowerReady_of_lowerReadyUC _
    (lowerReadyUC_instantiate idealEnvLive arrs idealEnvLive_hlib 60000 idealEnvG
      ge2021IdealQFTFullShor idealQFT_lowerReadyUC)
    idealQFT_hcall_is_satisfiable

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.idealShippedChannel_spec
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.idealShipped_lowerReady

/-! ### §3.1 — what holds UNCONDITIONALLY at the shipped channel

Positivity needs no wire condition, so these hold at every `dim` with no hypothesis beyond the input
being a genuine state. -/

/-- ★★★★★ **THE SHIPPED CHANNEL PRESERVES POSITIVITY**, at every `dim`, unconditionally. -/
theorem idealShipped_output_psd (dim : Nat) (s : GenuineState dim) :
    (c_eval (idealShippedChannel dim) s.rho).PosSemidef :=
  output_psd _ s

/-- ★★★★★ **AND ITS BAND READ IS NON-NEGATIVE**, at every band and every `dim`, unconditionally. -/
theorem idealShipped_bandDist_nonneg (dim lo k : Nat) (hfit : lo + k ≤ dim)
    (s : GenuineState dim) (x : Fin (2 ^ k)) :
    0 ≤ progBandDist (idealShippedChannel dim) lo k hfit s.rho x :=
  bandDist_nonneg _ lo k hfit s x

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.idealShipped_output_psd
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.idealShipped_bandDist_nonneg

/-! ## §4. THE WIRE BOUND IS PROVED, NOT ASSUMED

The task-critical half.  `wireOK` at the shipped variable environment FORCES `901 ≤ dim`, because the
shipped program names wire `ctrl = 900` in a bare `Circ.X`. -/

/-! ### §4.1 — ⚠ two restatements, declared (see the module header) -/

/-- `Circ.instantiate` preserves `.seq`.  ⚠ The fuel on the right is EXISTENTIAL: `instantiate`'s
`.seq` arm recurses at `fuel`, not `fuel + 1`, so the equal-fuel statement is false. -/
theorem instantiate_seq_exists (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (a b : Circ) :
    ∃ f : Nat, Circ.instantiate genv aenv fuel env (Circ.seq a b)
      = Circ.seq (Circ.instantiate genv aenv f env a) (Circ.instantiate genv aenv f env b) := by
  cases fuel with
  | zero => exact ⟨0, rfl⟩
  | succ n => exact ⟨n, rfl⟩

/-- `Circ.instantiate` keeps a bare `.X` bare **and does not move its wire**: at fuel `0` the
argument is untouched, at `fuel + 1` it is literalised to `GExpr.lit (q.eval env aenv)`.  The
EVALUATION EQUATION is the part `BandSeamOps.instantiate_X` does not carry and §4.2 needs. -/
theorem instantiate_X_eval (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (q : GExpr) :
    ∃ e : GExpr, Circ.instantiate genv aenv fuel env (Circ.X q) = Circ.X e
      ∧ e.eval env aenv = q.eval env aenv := by
  cases fuel with
  | zero => exact ⟨q, rfl, rfl⟩
  | succ n => exact ⟨GExpr.lit (q.eval env aenv), rfl, rfl⟩

/-- **THE SHIPPED PROGRAM'S SPINE, WITH THE GATE NAMED.**  `⨾` is `infixr:25 Circ.seq`, so the
program is right-nested and its 4th factor is the bare `Circ.X (v "ctrl")` of
`GE2021IdealQFT.lean:222`.  The witnesses are `_`, discharged by `rfl` against the shipped
definition — nothing is transcribed. -/
theorem ideal_program_spine_names_the_ctrl_X :
    ∃ (q1 q2 q3 rest : Circ),
      ge2021IdealQFTFullShor
        = Circ.seq q1 (Circ.seq q2 (Circ.seq q3
            (Circ.seq (Circ.X (GExpr.var "ctrl")) rest))) :=
  ⟨_, _, _, _, rfl⟩

/-! ### §4.2 — the spine survives instantiation, WITH the wire it names -/

/-- ★★★★★ **THE INSTANTIATED PROGRAM STILL NAMES `ctrl` IN A BARE `.X`.**

At every variable environment, array environment and fuel — including `fuel = 0`, which is the case
that matters, since under-fuelling is silent. -/
theorem idealProgAt_ctrl_spine (V : VarEnv) (aenv : ArrEnv) (fuel : Nat) :
    ∃ (r1 r2 r3 : Circ) (e : GExpr) (r4 : Circ),
      idealProgAt V aenv fuel
          = Circ.seq r1 (Circ.seq r2 (Circ.seq r3 (Circ.seq (Circ.X e) r4)))
        ∧ e.eval V aenv = (GExpr.var "ctrl").eval V aenv := by
  obtain ⟨q1, q2, q3, rest, hq⟩ := ideal_program_spine_names_the_ctrl_X
  have hdef : idealProgAt V aenv fuel
      = Circ.instantiate idealEnvLive aenv fuel V
          (Circ.seq q1 (Circ.seq q2 (Circ.seq q3
            (Circ.seq (Circ.X (GExpr.var "ctrl")) rest)))) := by
    rw [← hq]; rfl
  obtain ⟨f1, h1⟩ := instantiate_seq_exists idealEnvLive aenv fuel V q1
    (Circ.seq q2 (Circ.seq q3 (Circ.seq (Circ.X (GExpr.var "ctrl")) rest)))
  obtain ⟨f2, h2⟩ := instantiate_seq_exists idealEnvLive aenv f1 V q2
    (Circ.seq q3 (Circ.seq (Circ.X (GExpr.var "ctrl")) rest))
  obtain ⟨f3, h3⟩ := instantiate_seq_exists idealEnvLive aenv f2 V q3
    (Circ.seq (Circ.X (GExpr.var "ctrl")) rest)
  obtain ⟨f4, h4⟩ := instantiate_seq_exists idealEnvLive aenv f3 V (Circ.X (GExpr.var "ctrl")) rest
  obtain ⟨e', he, hev⟩ := instantiate_X_eval idealEnvLive aenv f4 V (GExpr.var "ctrl")
  exact ⟨_, _, _, e', _, by rw [hdef, h1, h2, h3, h4, he], hev⟩

/-- ★★★★★★ **`wireOK` FORCES THE CONTROL WIRE ON DEVICE.**

Four `.seq` peels — `wireOK` at a `.seq` IS the conjunction, definitionally — then the `.X` arm,
which IS `off + q.eval env aenv < dim`. -/
theorem idealProgAt_wireOK_puts_ctrl_on_device (V : VarEnv) (aenv : ArrEnv) (fuel dim : Nat)
    (hw : wireOK dim 0 (idealProgAt V aenv fuel) V aenv) :
    (GExpr.var "ctrl").eval V aenv < dim := by
  obtain ⟨r1, r2, r3, e, r4, hsp, hev⟩ := idealProgAt_ctrl_spine V aenv fuel
  rw [hsp] at hw
  have p1 : wireOK dim 0 (Circ.seq r2 (Circ.seq r3 (Circ.seq (Circ.X e) r4))) V aenv := hw.2
  have p2 : wireOK dim 0 (Circ.seq r3 (Circ.seq (Circ.X e) r4)) V aenv := p1.2
  have p3 : wireOK dim 0 (Circ.seq (Circ.X e) r4) V aenv := p2.2
  have p4 : (0 : Nat) + e.eval V aenv < dim := p3.1
  omega

/-- ★★★★★★ **AND AT THE SHIPPED ENVIRONMENT THAT IS `901 ≤ dim`.**

`idealEnvG` binds `ctrl = 900` (`GE2021Paper.lean:1247`, and `idealEnvG = fullEnvG` by
`PinnedSeam.idealEnvG_is_fullEnvG`), so the bound is READ OFF THE SHIPPED ENVIRONMENT rather than
chosen.  ⇒ the `901 ≤ D` conjunct `PinnedSeam.IdealBandSeam` carries by hand is a CONSEQUENCE of the
wire condition, not an independent stipulation. -/
theorem idealShipped_wireOK_forces_901 (fuel dim : Nat)
    (hw : wireOK dim 0 (idealProgAt idealEnvG arrs fuel) idealEnvG arrs) : 901 ≤ dim := by
  have h := idealProgAt_wireOK_puts_ctrl_on_device idealEnvG arrs fuel dim hw
  have hc : (GExpr.var "ctrl").eval idealEnvG arrs = 900 := rfl
  omega

/-- ★ The binding itself, named — so a future edit to `idealEnvG` breaks THIS module too. -/
theorem shipped_ctrl_binding : (GExpr.var "ctrl").eval idealEnvG arrs = 900 := rfl

/-! ### §4.3 — ★★★★★ `wireOK` IS MONOTONE IN THE DEVICE WIDTH

This is what makes the residue a FINITE amount of work rather than an unbounded family.  Every clause
of `wireOK` is either a device bound `… < dim` (monotone) or a DISTINCTNESS condition that does not
mention `dim` at all.  ⇒ one proof of `wireOK 901 0 idealShipped idealEnvG arrs` would discharge
§5's hypothesis at EVERY `dim ≥ 901` at once, and §4 shows no smaller `dim` can work.

⚠ The `.ctrl` case is where the language's asymmetry shows: `wireOK` names only `.ctrl q (.Rz t _)`
and is `False` on every other controlled body, exactly matching `lowerReady`'s `ctrlRz` guard.  Those
17 branches are closed by absurdity, not by an argument. -/
theorem wireOK_mono (d1 d2 : Nat) (hd : d1 ≤ d2) (aenv : ArrEnv) :
    ∀ (c : Circ) (env : VarEnv) (off : Nat),
      wireOK d1 off c env aenv → wireOK d2 off c env aenv := by
  intro c
  induction c with
  | skip => intro _ _ _; trivial
  | X q =>
      intro env off hw
      have h : off + q.eval env aenv < d1 := hw
      show off + q.eval env aenv < d2
      omega
  | CX a b =>
      intro env off hw
      obtain ⟨h1, h2, hne⟩ := hw
      exact ⟨by omega, by omega, hne⟩
  | CCX a b c =>
      intro env off hw
      obtain ⟨h1, h2, h3, hab, hac, hbc⟩ := hw
      exact ⟨by omega, by omega, by omega, hab, hac, hbc⟩
  | H q =>
      intro env off hw
      have h : off + q.eval env aenv < d1 := hw
      show off + q.eval env aenv < d2
      omega
  | Rz q k =>
      intro env off hw
      have h : off + q.eval env aenv < d1 := hw
      show off + q.eval env aenv < d2
      omega
  | measure q s =>
      intro env off hw
      have h : off + q.eval env aenv < d1 := hw
      show off + q.eval env aenv < d2
      omega
  | cif cq b ih =>
      intro env off hw
      obtain ⟨h1, h2⟩ := hw
      exact ⟨by omega, ih env off h2⟩
  | ctrl cq b _ =>
      intro env off hw
      cases b
      case Rz t k =>
        obtain ⟨h1, h2, hne⟩ := hw
        exact ⟨by omega, by omega, hne⟩
      all_goals exact False.elim hw
  | embed o b ih => intro env off hw; exact ih env (off + o.eval env aenv) hw
  | ite p a b iha ihb =>
      intro env off hw
      by_cases hp : p.eval env aenv
      · have h : wireOK d1 off a env aenv := by simpa [wireOK, hp] using hw
        simpa [wireOK, hp] using iha env off h
      · have h : wireOK d1 off b env aenv := by simpa [wireOK, hp] using hw
        simpa [wireOK, hp] using ihb env off h
  | seq a b iha ihb =>
      intro env off hw
      exact ⟨iha env off hw.1, ihb env off hw.2⟩
  | forRange v lo hi b ih =>
      intro env off hw k hk
      exact ih _ off (hw k hk)
  | forRangeH v lo hi b ih =>
      intro env off hw k hk
      exact ih _ off (hw k hk)
  | forRangeDown v hi b ih =>
      intro env off hw k hk
      exact ih _ off (hw k hk)
  | call _ _ => intro _ _ hw; exact False.elim hw
  | inv _ _ => intro _ _ hw; exact False.elim hw
  | prim _ _ => intro _ _ hw; exact False.elim hw

/-- ★★★★★ **THE RESIDUE, REDUCED TO ONE DIMENSION.**  A proof of the wire condition at the tight
dimension `901` gives it — and hence §5's whole conclusion — at every legal device width. -/
theorem wireOK_at_901_suffices (dim : Nat) (hd : 901 ≤ dim)
    (h : wireOK 901 0 idealShipped idealEnvG arrs) :
    wireOK dim 0 idealShipped idealEnvG arrs :=
  wireOK_mono 901 dim hd arrs idealShipped idealEnvG 0 h

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.instantiate_seq_exists
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.instantiate_X_eval
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.ideal_program_spine_names_the_ctrl_X
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.idealProgAt_ctrl_spine
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.idealProgAt_wireOK_puts_ctrl_on_device
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.idealShipped_wireOK_forces_901
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.shipped_ctrl_binding
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.wireOK_mono
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.wireOK_at_901_suffices

/-! ## §5. THE SHIPPED PROGRAM'S BAND READ IS A PROBABILITY

⚠ Under the named residue `hw`.  §4 proves `hw` is not free at a small dimension, and §6.4 proves the
conclusion is reachable. -/

/-- ★★★★★★ **THE SHIPPED IDEAL-QFT PROGRAM'S CHANNEL IS TRACE-PRESERVING.** -/
theorem idealShipped_trace_eq_one (dim : Nat)
    (hw : wireOK dim 0 idealShipped idealEnvG arrs) (s : GenuineState dim) :
    Matrix.trace (c_eval (idealShippedChannel dim) s.rho) = 1 :=
  lowered_trace_eq_one idealShipped idealShipped_lowerReady idealEnvG arrs hw
    (idealShippedChannel dim) (idealShippedChannel_spec dim) s

/-- ★★★★★★ **AND ITS BAND READ IS A PROBABILITY DISTRIBUTION — `∑ = 1` EXACTLY.** -/
theorem idealShipped_bandDist_is_a_probability (dim : Nat)
    (hw : wireOK dim 0 idealShipped idealEnvG arrs) (lo k : Nat) (hfit : lo + k ≤ dim)
    (s : GenuineState dim) :
    IsBandProbability (progBandDist (idealShippedChannel dim) lo k hfit s.rho) :=
  bandDist_is_a_probability idealShipped idealShipped_lowerReady idealEnvG arrs hw
    (idealShippedChannel dim) (idealShippedChannel_spec dim) lo k hfit s

/-- ★★★★★★ **…on the RECORD BAND `[500, 506)`** — the band Ekerå–Håstad post-processing consumes,
pinned to `RecordBandSeam`'s own constants so the two arms cannot drift.

⚠ `hfit` is DERIVED from `hw` (§4), not assumed: the wire condition already forces `901 ≤ dim`. -/
theorem idealShipped_recordBand_is_a_probability (dim : Nat)
    (hw : wireOK dim 0 idealShipped idealEnvG arrs) (s : GenuineState dim) :
    IsBandProbability (progBandDist (idealShippedChannel dim) 500 6
      (by have := idealShipped_wireOK_forces_901 60000 dim hw; omega) s.rho) :=
  idealShipped_bandDist_is_a_probability dim hw 500 6 _ s

/-- ★★★★★★ **THE COLUMN'S OWN OBLIGATION NOW CARRIES A PROBABILITY.**

`PinnedSeam.IdealBandSeam` was built with `901 ≤ D` and `rho ≠ 0` as HAND-WRITTEN conjuncts, and with
no statement at all about the number being a probability.  Both conjuncts are DERIVED here — the
first from `wireOK` (§4), the second from `GenuineState` (§1.1) — and the seam is delivered together
with `IsBandProbability` on the very distribution it pins.

⇒ a consumer of `IdealBandSeam` at the shipped instantiation is now entitled to `0 ≤ P x`,
`∑ P = 1`, and hence `P x ≤ 1`, rather than to an unnormalised real-valued function. -/
theorem shipped_seam_distribution_is_a_probability (dim : Nat)
    (hw : wireOK dim 0 idealShipped idealEnvG arrs) (s : GenuineState dim)
    (lo k : Nat) (hfit : lo + k ≤ dim) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.IdealBandSeam
        idealEnvG arrs 60000 dim lo k hfit s.rho
        (progBandDist (idealShippedChannel dim) lo k hfit s.rho)
      ∧ IsBandProbability (progBandDist (idealShippedChannel dim) lo k hfit s.rho) :=
  ⟨⟨idealShipped_wireOK_forces_901 60000 dim hw, s.rho_ne_zero,
     idealShippedChannel dim, idealShippedChannel_spec dim, rfl⟩,
   idealShipped_bandDist_is_a_probability dim hw lo k hfit s⟩

/-- ★ The band constants are `RecordBandSeam`'s, by `rfl` — not chosen here. -/
theorem band_constants_are_the_record_ones :
    (500 : Nat) = FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.ge2021RecordBandLo
    ∧ (6 : Nat) = FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.ge2021RecordBandWidth :=
  ⟨rfl, rfl⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.idealShipped_trace_eq_one
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.idealShipped_bandDist_is_a_probability
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.idealShipped_recordBand_is_a_probability
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.shipped_seam_distribution_is_a_probability
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.band_constants_are_the_record_ones

/-! ## §6. ⚠ ANTI-VACUITY — four controls, each attributable

Every control mentions `progBandDist` / `GenuineState` / the shipped `ctrl` wire, so none of them
would survive deleting this module's content. -/

/-! ### §6.1 — the `rho = 0` degeneracy, and how the record kills it -/

/-- The band marginal of the zero matrix is zero, at every band and outcome. -/
theorem partialMeasDensityAt_zero (D lo k : Nat) (hfit : lo + k ≤ D) (x : Fin (2 ^ k)) :
    partialMeasDensityAt D lo k hfit x (0 : Matrix (Fin (2 ^ D)) (Fin (2 ^ D)) ℂ) = 0 := by
  simp [partialMeasDensityAt]

/-- ⚠★★★★★★ **CONTROL 1 — AT `rho = 0` EVERY PROGRAM REALISES THE ALL-ZERO "DISTRIBUTION".**

`BaseCom.c_eval_zero` (SQIR's `c_eval_0`) sends `0` to `0`, so the band read of ANY channel — the
shipped ideal one included — is identically `0` there. -/
theorem bandDist_at_the_zero_input {D : Nat} (c : BaseCom D) (lo k : Nat) (hfit : lo + k ≤ D) :
    progBandDist c lo k hfit (0 : DensityMat D) = fun _ => 0 := by
  funext x
  show partialMeasDensityAt D lo k hfit x (c_eval c 0) = 0
  rw [BaseCom.c_eval_zero]
  exact partialMeasDensityAt_zero D lo k hfit x

/-- ⚠★★★★★★ **…SO THE NORMALIZATION IS GENUINELY FALSE THERE, AND §1's RECORD IS WHAT EXCLUDES IT.**

Three conjuncts, all about the SAME band observable:
* the zero input's band read sums to `0`;
* `0 ≠ 1`, so `IsBandProbability` FAILS at the zero input;
* no `GenuineState` has `rho = 0`.

⇒ `GenuineState` is load-bearing: drop the `unitTrace` field and §2's conclusion is refuted by a
named term.  ⚠ ATTRIBUTABLE: the same `c`, `lo`, `k` appear in all three. -/
theorem zero_input_refutes_normalization_and_is_excluded {D : Nat} (c : BaseCom D)
    (lo k : Nat) (hfit : lo + k ≤ D) :
    (∑ x : Fin (2 ^ k), progBandDist c lo k hfit (0 : DensityMat D) x) = 0
    ∧ ¬ IsBandProbability (progBandDist c lo k hfit (0 : DensityMat D))
    ∧ ∀ s : GenuineState D, s.rho ≠ 0 := by
  have hz : (∑ x : Fin (2 ^ k), progBandDist c lo k hfit (0 : DensityMat D) x) = 0 := by
    rw [bandDist_at_the_zero_input c lo k hfit]; simp
  refine ⟨hz, ?_, fun s => s.rho_ne_zero⟩
  intro hp
  have hbad : (0 : ℝ) = 1 := hz.symm.trans hp.2
  norm_num at hbad

/-! ### §6.2 — the undersized-`dim` degeneracy, on the SHIPPED control wire -/

/-- ⚠★★★★★ **`pad_u dim 900 X = 0` WHENEVER `dim ≤ 900`** — `pad_u_ill_typed`, at the shipped `ctrl`
wire.  This is `PinnedSeam` §8's observation, as an equation about the gate rather than prose. -/
theorem X_at_ctrl_is_zero (dim : Nat) (h : dim ≤ 900) :
    uc_eval (BaseUCom.X 900 : BaseUCom dim) = 0 := by
  show ueval_r dim 900 BaseUCom.U_X = 0
  show pad_u dim 900 (rotation Real.pi 0 Real.pi) = 0
  exact pad_u_ill_typed _ h

/-- ⚠★★★★★★ **CONTROL 2 — AT `dim ≤ 900` THE CONTROL GATE'S CHANNEL IS THE ZERO MAP.**

So `lowers` passing says nothing: `Circ.X` lowers UNCONDITIONALLY (`toBaseCom`'s `.X` arm performs no
wire-bound check), and the resulting `Com.embedU` annihilates every input. -/
theorem ctrl_gate_channel_is_zero_when_undersized (dim : Nat) (h : dim ≤ 900)
    (rho : DensityMat dim) :
    c_eval (Com.embedU (BaseUCom.X 900) : BaseCom dim) rho = 0 := by
  show uc_eval (BaseUCom.X 900 : BaseUCom dim) * rho
      * (uc_eval (BaseUCom.X 900 : BaseUCom dim)).conjTranspose = 0
  rw [X_at_ctrl_is_zero dim h]
  simp

/-- ⚠★★★★★★ **…AND THAT BREAKS NORMALIZATION, WHILE `wireOK` EXCLUDES IT.**

Three conjuncts about the SAME `dim`:
* the control gate's band read sums to `0` at every genuine input, so `IsBandProbability` is FALSE;
* yet the gate still lowers (`Circ.X` has no bound check), so `lowers` is no guard;
* and `wireOK` at the shipped environment REFUTES `dim ≤ 900` (§4).

⇒ the wire condition is load-bearing for the normalization half, exactly as
`BaseComPositivity.positivity_does_not_give_normalization` predicts — and here at the SHIPPED wire
rather than at a toy index. -/
theorem undersized_dim_refutes_normalization_and_is_excluded (dim : Nat) (h : dim ≤ 900)
    (lo k : Nat) (hfit : lo + k ≤ dim) (rho : DensityMat dim) (fuel : Nat) :
    (∑ x : Fin (2 ^ k),
        progBandDist (Com.embedU (BaseUCom.X 900) : BaseCom dim) lo k hfit rho x) = 0
    ∧ (Circ.X (GExpr.lit 900)).toBaseCom arrs dim idealEnvG 0
        = some (Com.embedU (BaseUCom.X (0 + 900)))
    ∧ ¬ wireOK dim 0 (idealProgAt idealEnvG arrs fuel) idealEnvG arrs := by
  refine ⟨?_, rfl, ?_⟩
  · have hz : ∀ x : Fin (2 ^ k),
        progBandDist (Com.embedU (BaseUCom.X 900) : BaseCom dim) lo k hfit rho x = 0 := by
      intro x
      show partialMeasDensityAt dim lo k hfit x
        (c_eval (Com.embedU (BaseUCom.X 900) : BaseCom dim) rho) = 0
      rw [ctrl_gate_channel_is_zero_when_undersized dim h rho]
      exact partialMeasDensityAt_zero dim lo k hfit x
    simp [hz]
  · intro hw
    have := idealShipped_wireOK_forces_901 fuel dim hw
    omega

/-! ### §6.3 — positivity really is the free half -/

/-- ⚠★★★★ **CONTROL 3 — THE WIRE CONDITION IS SPENT ONLY ON NORMALIZATION.**

`idealShipped_bandDist_nonneg` takes NO `wireOK`, and §6.2 exhibits a `dim` at which the same channel
is trace-DESTROYING.  Recorded so nobody adds a spurious `wireOK` to the positivity statements "for
symmetry", and so nobody reads §3.1 as normalization. -/
theorem positivity_needs_no_wire_condition (dim lo k : Nat) (hfit : lo + k ≤ dim)
    (s : GenuineState dim) (x : Fin (2 ^ k)) :
    0 ≤ progBandDist (idealShippedChannel dim) lo k hfit s.rho x :=
  idealShipped_bandDist_nonneg dim lo k hfit s x

/-! ### §6.4 — the residue is not a black hole: §2 has a NON-VACUOUS instance at the shipped
configuration

⚠ This is the control that matters.  `wireOK` for the whole instantiated program is open (module
header), so §5's theorems are conditional.  A conditional theorem whose hypothesis were UNSATISFIABLE
would be worthless.  Here is a fully concrete instance of §2 — shipped dimension `901`, shipped record
band `[500, 506)`, a gate on the shipped control wire `900`, and a named genuine input — with every
hypothesis discharged. -/

/-- A one-gate program on the SHIPPED control wire. -/
def ctrlXProgram : Circ := Circ.X (GExpr.lit 900)

/-- It is `lowerReady`. -/
theorem ctrlXProgram_lowerReady : lowerReady ctrlXProgram = true := rfl

/-- Its wire condition holds at exactly the dimension §4 forces, and NOT below it. -/
theorem ctrlXProgram_wireOK (env : VarEnv) (aenv : ArrEnv) :
    wireOK 901 0 ctrlXProgram env aenv := by
  show 0 + 900 < 901
  omega

/-- …and it lowers to the gate on wire `900`. -/
theorem ctrlXProgram_lowers (env : VarEnv) (aenv : ArrEnv) :
    ctrlXProgram.toBaseCom aenv 901 env 0 = some (Com.embedU (BaseUCom.X (0 + 900))) := rfl

/-- ⚠★★★★★★ **CONTROL 4 — §2 IS INSTANTIABLE AT THE SHIPPED CONFIGURATION.**

`D = 901`, band `[500, 506)`, input `|0⟩⟨0|`, program a gate on wire `900`: the band read IS a
probability distribution, and the sum is exactly `1`.

⇒ `bandDist_is_a_probability`'s hypothesis block is SATISFIABLE at the shipped dimension and the
shipped band, so §5's conditional form is not conditional on an empty premise.  What §5 still owes is
`wireOK` for the WHOLE program, not the existence of any model at all. -/
theorem shipped_configuration_admits_a_band_probability :
    IsBandProbability (progBandDist (Com.embedU (BaseUCom.X (0 + 900)) : BaseCom 901) 500 6
      (by omega) (zeroKetState 901).rho)
    ∧ (∑ x : Fin (2 ^ 6), progBandDist (Com.embedU (BaseUCom.X (0 + 900)) : BaseCom 901) 500 6
        (by omega) (zeroKetState 901).rho x) = 1 := by
  have h := bandDist_is_a_probability ctrlXProgram ctrlXProgram_lowerReady [] arrs
    (ctrlXProgram_wireOK [] arrs) (Com.embedU (BaseUCom.X (0 + 900)))
    (ctrlXProgram_lowers [] arrs) 500 6 (by omega) (zeroKetState 901)
  exact ⟨h, h.2⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.partialMeasDensityAt_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.bandDist_at_the_zero_input
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.zero_input_refutes_normalization_and_is_excluded
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.X_at_ctrl_is_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.ctrl_gate_channel_is_zero_when_undersized
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.undersized_dim_refutes_normalization_and_is_excluded
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.positivity_needs_no_wire_condition
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.ctrlXProgram_lowerReady
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.ctrlXProgram_wireOK
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.ctrlXProgram_lowers
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability.shipped_configuration_admits_a_band_probability

end

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandIsAProbability
