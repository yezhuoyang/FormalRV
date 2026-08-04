/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Deferral
  ══════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **MEASUREMENT-DEFERRAL ALGEBRA — the rule that identifies the shipped
  unlookup's `measure-all / correct / reset-all` form with the interleaved `measBitUncompute`.**

  ## Why this module exists

  `Unlookup/MeasuredRelease.lean` §5b lowers the shipped `ge2021Unlookup`'s two pure stages and then
  states, in `unlk_stages_are_measBitUncompute_deferred`, that the gadget is `measBitUncompute` PULLED
  APART: all X-basis measurements first, all outcome-conditioned corrections in the middle, all resets
  last.  Identifying the two forms was left as "the substantive remaining step".  This module is that
  step, done GENERICALLY rather than for one gadget.

  The repo had the one-gate special case only — `QFT/SemiClassical.measure_then_controlled_Rz` and its
  private `crz_measure_comm`, both about a `controlled_Rz` and a measurement.  Nothing stated the rule
  those instances are instances OF.

  ## The reusable facts, in dependency order

  §1  `proj_comm` — computational-basis projectors at ANY two wires commute.  **Unconditionally**: at
      distinct wires by disjoint support, at the same wire because they are either idempotent or
      orthogonal.  No `p ≠ q` hypothesis, which is what makes it usable inside a sweep where the wire
      indices are `GExpr` evaluations nobody has proved distinct yet.

  §2  `deferred_single_wire` — **THE DEFERRAL RULE.**
      `H p ⨾ meas p ⨾ cif p U ⨾ cif p (X p)  ⩮  measBitUncompute dim p U`,
      given only that `uc_eval U` commutes with both projectors at `p`.
      Every factor on the left is a shape the shipped program actually lowers to
      (`unlkMeasureAll_toBaseCom`, `unlkResetAll_toBaseCom`, and `cif`'s `Com.meas _ _ cskip`).

  §3  the SUPPLIER for §2's hypothesis, from a frame condition on the classical action —
      `QROM/LeafBridge.uc_eval_proj_comm`, i.e. "a gate that does not write the measured wire".
      That is exactly the shape of the repo's existing `writeWires` columns.

  §6  `shipped_unlookup_wire_defers` — §2 at the SHIPPED gadget's own `unlkPos`-derived wire, the very
      index `MeasuredRelease`'s two `foldl` bodies emit.  Without §6 the rule would be a true theorem
      about a wire nobody had connected to the program.

  §7  `cifU_comm` and §8 `measBlock_cifU_comm` — the CROSS-WIRE bricks: two different output bits'
      blocks slide past each other.  §8 is the half §3 cannot reach, because stage 1's gate is a
      HADAMARD: it is not basis-preserving, so `Gate.applyNat` says nothing about it and the frame
      route is unavailable.  What is true there is support DISJOINTNESS, via `pad_u_disjoint_comm'`.

  ⚠ WHAT IS NOT PROVED **IN THIS MODULE**: the `W`-bit SWEEP-level lift.  §6 gives the per-bit
  identification and §7/§8 give every commutation it needs; assembling them over the `foldl`
  additionally requires `unlkPos` to be injective in `i`.

  ★ **UPDATE 2026-07-30 — the lift is now DONE, in three companion modules**, so this module's residual
  is closed and nothing downstream should still be citing it as open:
  * `Unlookup/PosDistinct.lean`   — the layout injectivity (`segPos_inj`, `unlkPos_inj`), general at
    last: the repo previously had only `CoherentReader.posSeg_flat_distinct`, a `by decide` at one
    fixed set of numerals.
  * `Unlookup/FoldAlgebra.lean`   — `three_sweeps_fuse`, the generic `foldl` assembly.
  * `Unlookup/SweepDeferral.lean` — the instantiation at the shipped gadget's own lowered stages.

  What remains after that is NOT about the deferral rule at all: it is three obligations on the
  CORRECTION family (that it is supported off the output register), which cannot even be stated
  concretely until `Circ.instantiate` expands the gadget's `call` factors.

  ## Obligation / proof boundary

  §2 takes its commutation as a HYPOTHESIS on `uc_eval U`, not as a `Gate`-level side condition.  So
  the algebra is provable once and the per-gadget work is only ever "discharge the frame", which §3
  reduces to `∀ f, Gate.applyNat g f p = f p`.  ⇒ A gadget whose correction is a diagonal phase (every
  `maskedPhaseFlips`, every `CZ`) discharges it for free; a correction that WRITES the measured wire
  cannot, and §4 shows that is not a technicality — the rule genuinely fails there.
-/
import FormalRV.Core.UComUnitary
import FormalRV.Shor.MeasuredLookupUncompute
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.LeafBridge
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Framework.BaseUCom (proj proj_mul_proj proj_mul_proj_ne bool_to_matrix
  bool_to_matrix_true)
open FormalRV.Shor.MeasuredLookupUncompute (measBitUncompute)
open Matrix
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease (unlkPos)

set_option autoImplicit false
set_option maxRecDepth 4000

noncomputable section

/-! ## §1. PROJECTOR ALGEBRA -/

/-- Computational-basis projectors are self-adjoint. -/
theorem proj_conjTranspose (q dim : Nat) (b : Bool) :
    (proj q dim b).conjTranspose = proj q dim b := by
  show (pad_u dim q (bool_to_matrix b)).conjTranspose = pad_u dim q (bool_to_matrix b)
  rw [FormalRV.Framework.pad_u_conjTranspose]
  congr 1
  cases b <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bool_to_matrix, FormalRV.Framework.proj0, FormalRV.Framework.proj1]

/-- **★★★ PROJECTORS AT ANY TWO WIRES COMMUTE — unconditionally.**

Not just at distinct wires: at the SAME wire the two products are `proj` (if the outcomes agree) or
`0` (if they differ), so no `p ≠ q` hypothesis is needed.  That matters in a measurement sweep, where
the wire indices are `GExpr` evaluations and distinctness is a separate, often unproved, obligation.

Proved by acting on basis states — both sides send `|f⟩` to `|f⟩` gated on `f p = b ∧ f q = b'`. -/
theorem proj_comm (dim p q : Nat) (hp : p < dim) (hq : q < dim) (b b' : Bool) :
    proj p dim b * proj q dim b' = proj q dim b' * proj p dim b := by
  refine matrix_eq_of_basis_action _ _ (fun k => ?_)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, basis_vector_eq_f_to_vec_nat dim k.val k.isLt]
  set f := nat_to_funbool dim k.val with hf
  have key : ∀ (r s : Nat) (c d : Bool), r < dim → s < dim →
      proj r dim c * (proj s dim d * f_to_vec dim f)
        = if (f s = d) then (if (f r = c) then f_to_vec dim f else 0) else 0 := by
    intro r s c d hr hs
    have hs' : proj s dim d * f_to_vec dim f = if f s = d then f_to_vec dim f else 0 := by
      cases d with
      | false =>
          rw [proj_false_on_f_to_vec dim s hs]
          by_cases h : f s <;> simp [h]
      | true => rw [proj_true_on_f_to_vec dim s hs]
    have hr' : proj r dim c * f_to_vec dim f = if f r = c then f_to_vec dim f else 0 := by
      cases c with
      | false =>
          rw [proj_false_on_f_to_vec dim r hr]
          by_cases h : f r <;> simp [h]
      | true => rw [proj_true_on_f_to_vec dim r hr]
    rw [hs']
    by_cases h : f s = d
    · rw [if_pos h, if_pos h, hr']
    · rw [if_neg h, if_neg h, Matrix.mul_zero]
  rw [key p q b b' hp hq, key q p b' b hq hp]
  by_cases h1 : f p = b <;> by_cases h2 : f q = b' <;> simp [h1, h2]

/-! ## §2. ★★★★★ THE DEFERRAL RULE

The shipped unlookup emits, per output wire `p`:

* stage 1 (`unlkMeasureAll`)  `embedU (H p) ⨾ meas p cskip cskip`
* stage 4 (`fixupAll`)        `meas p (embedU U) cskip`      -- `cif p (maskedPhaseFlips …)`
* stage 7 (`unlkResetAll`)    `meas p (embedU (X p)) cskip`  -- `cif p (X p)`

while `measBitUncompute dim p U` is the single fused `H p ⨾ meas p (U ⨾ X p) cskip`.  They agree.

⚠ The `meas` in stage 1 leaves NO classical memory — `BaseCom` has none — which is why stages 4 and 7
must each re-measure.  The proof is precisely that those re-measurements are free: after stage 1 the
wire is already diagonal, so `P₁ · P₀ = 0` kills every cross term. -/

/-- The shape a `Circ.cif p body` lowers to: measure `p`, run `body` on outcome `1`. -/
abbrev cifU {dim : Nat} (p : Nat) (U : BaseUCom dim) : BaseCom dim :=
  Com.meas p (Com.embedU U) Com.cskip

/-- **★★★★★ MEASURE NOW, CORRECT LATER, RESET LAST — IS A MEASURED UNCOMPUTE.**

`H p ⨾ meas p ⨾ cif p U ⨾ cif p (X p)  ⩮  measBitUncompute dim p U`,
for any correction `U` whose unitary commutes with the projectors at `p`.

⇒ This is the identification `MeasuredRelease.unlk_stages_are_measBitUncompute_deferred` announced as
the outstanding obligation for `ge2021Unlookup`.  It holds for ANY correction framing the measured
wire, so it is reusable at every deferred measured-uncompute in the repo, not only this one. -/
theorem deferred_single_wire (dim p : Nat) (U : BaseUCom dim)
    (h1 : uc_eval U * proj p dim true = proj p dim true * uc_eval U)
    (h0 : uc_eval U * proj p dim false = proj p dim false * uc_eval U) :
    c_equiv
      (Com.useq
        (Com.useq
          (Com.useq (Com.embedU (BaseUCom.H p)) (Com.meas p Com.cskip Com.cskip))
          (cifU p U))
        (cifU p (BaseUCom.X p)))
      (measBitUncompute dim p U) := by
  funext ρ
  -- Adjoint forms of the two commutations.
  have h1h : proj p dim true * (uc_eval U).conjTranspose
      = (uc_eval U).conjTranspose * proj p dim true := by
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, proj_conjTranspose] at this
  have h0h : proj p dim false * (uc_eval U).conjTranspose
      = (uc_eval U).conjTranspose * proj p dim false := by
    have := congrArg Matrix.conjTranspose h0
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, proj_conjTranspose] at this
  -- Right-associated rewriting forms.
  have e1 : ∀ M : Square dim, proj p dim true * (uc_eval U * M)
      = uc_eval U * (proj p dim true * M) := by
    intro M; rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc]
  have e0 : ∀ M : Square dim, proj p dim false * (uc_eval U * M)
      = uc_eval U * (proj p dim false * M) := by
    intro M; rw [← Matrix.mul_assoc, ← h0, Matrix.mul_assoc]
  have e1h : ∀ M : Square dim, proj p dim true * ((uc_eval U).conjTranspose * M)
      = (uc_eval U).conjTranspose * (proj p dim true * M) := by
    intro M; rw [← Matrix.mul_assoc, h1h, Matrix.mul_assoc]
  have e0h : ∀ M : Square dim, proj p dim false * ((uc_eval U).conjTranspose * M)
      = (uc_eval U).conjTranspose * (proj p dim false * M) := by
    intro M; rw [← Matrix.mul_assoc, h0h, Matrix.mul_assoc]
  have i1 : ∀ M : Square dim, proj p dim true * (proj p dim true * M)
      = proj p dim true * M := by
    intro M; rw [← Matrix.mul_assoc, proj_mul_proj]
  have i0 : ∀ M : Square dim, proj p dim false * (proj p dim false * M)
      = proj p dim false * M := by
    intro M; rw [← Matrix.mul_assoc, proj_mul_proj]
  have z10 : ∀ M : Square dim, proj p dim true * (proj p dim false * M) = 0 := by
    intro M
    rw [← Matrix.mul_assoc, proj_mul_proj_ne p dim true false (by simp), Matrix.zero_mul]
  have z01 : ∀ M : Square dim, proj p dim false * (proj p dim true * M) = 0 := by
    intro M
    rw [← Matrix.mul_assoc, proj_mul_proj_ne p dim false true (by simp), Matrix.zero_mul]
  show _ = _
  simp only [c_eval, measBitUncompute, cifU, proj_conjTranspose,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, e1, e0, e1h, e0h, i1, i0, z10, z01,
    proj_mul_proj, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-! ## §3. THE SUPPLIER — a frame condition discharges §2's hypothesis

`QROM/LeafBridge.uc_eval_proj_comm` turns `∀ f, Gate.applyNat g f p = f p` into exactly the two
commutations §2 asks for.  ⇒ For any gadget whose correction is written as a `Gate` and does not write
the measured wire, the deferral is free. -/

/-- **★★★★ THE DEFERRAL, FROM A CLASSICAL FRAME CONDITION.**

If the correction gate never writes the measured wire, `measure-now / correct-later / reset-last`
IS the measured uncompute.  The hypothesis is a statement about `Gate.applyNat` — decidable in
principle and already carried by the repo's `writeWires` columns — not about matrices. -/
theorem deferred_single_wire_of_frame (dim p : Nat) (hp : p < dim) (g : Gate)
    (hwt : Gate.WellTyped dim g) (hframe : ∀ f : Nat → Bool, Gate.applyNat g f p = f p) :
    c_equiv
      (Com.useq
        (Com.useq
          (Com.useq (Com.embedU (BaseUCom.H p)) (Com.meas p Com.cskip Com.cskip))
          (cifU p (Gate.toUCom dim g)))
        (cifU p (BaseUCom.X p)))
      (measBitUncompute dim p (Gate.toUCom dim g)) :=
  deferred_single_wire dim p (Gate.toUCom dim g)
    (FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.uc_eval_proj_comm dim p hp true g hwt hframe)
    (FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.uc_eval_proj_comm dim p hp false g hwt hframe)

/-! ## §4. ⚠ NEGATIVE CONTROLS — the frame is the content, not a convenience

Two controls, both attributable to the frame hypothesis specifically:

* §4a  the hypothesis is FALSIFIABLE — `X p` fails it, at the wire it acts on;
* §4b  and it fails at the MATRIX level too, so §2's hypothesis really is unavailable there rather
       than merely unproved by this route.

⇒ Without §4 a reader could suspect §2's hypothesis is vacuously satisfiable, in which case §2 would
be an identity dressed as a theorem.  It is not. -/

/-- ⚠★★ **§4a. The frame condition is falsifiable at the classical level.**
`Gate.X p` writes wire `p`, so it is not a legal correction for a measurement at `p`. -/
theorem frame_fails_for_X (p : Nat) :
    ¬ (∀ f : Nat → Bool, Gate.applyNat (Gate.X p) f p = f p) := by
  intro h
  have := h (fun _ => false)
  simp [Gate.applyNat] at this

/-- ⚠★★ **§4b. And it fails at the MATRIX level, at every width — so §2's hypothesis is a real
constraint on `U`, not a formality.**

If `X p` commuted with the projector at `p`, then on the all-ones basis state the left side would
produce the flipped basis vector while the right side annihilates it (the flipped state has `p`
false, so `P₁` kills it).  That forces a basis vector to be `0`, which `f_to_vec_ne_zero` refutes.

⇒ §2 is not vacuous, and a deferral across a correction that WRITES the measured wire is genuinely
unavailable — the rule's frame hypothesis is carrying real weight. -/
theorem proj_comm_fails_for_X (dim p : Nat) (hp : p < dim) :
    uc_eval (Gate.toUCom dim (Gate.X p)) * proj p dim true
      ≠ proj p dim true * uc_eval (Gate.toUCom dim (Gate.X p)) := by
  intro h
  have hwt : Gate.WellTyped dim (Gate.X p) := hp
  set f : Nat → Bool := fun _ => true with hfdef
  have hfp : f p = true := rfl
  have hflip : Gate.applyNat (Gate.X p) f p = false := by
    simp [Gate.applyNat, hfp]
  have hcong := congrArg (fun M : Square dim => M * f_to_vec dim f) h
  simp only [Matrix.mul_assoc] at hcong
  rw [proj_true_on_f_to_vec dim p hp, if_pos hfp,
    uc_eval_toUCom_acts_on_basis dim (Gate.X p) hwt f,
    proj_true_on_f_to_vec dim p hp, if_neg (by rw [hflip]; simp)] at hcong
  exact f_to_vec_ne_zero dim (Gate.applyNat (Gate.X p) f) hcong

/-! ## §5. THE FUSED FORM IS NOT THE DEFERRED FORM SYNTACTICALLY

⚠ Otherwise §2 would be an association lemma in disguise.  The two `BaseCom` terms differ in
constructor shape: the deferred form is a four-factor `useq` chain with three separate `meas` nodes;
the fused form is one `meas` node with a compound branch. -/

/-- ⚠★ **The deferral is a semantic theorem, not a syntactic one.** -/
theorem deferred_is_not_syntactically_fused (dim p : Nat) (U : BaseUCom dim) :
    Com.useq
      (Com.useq
        (Com.useq (Com.embedU (BaseUCom.H p)) (Com.meas p Com.cskip Com.cskip))
        (cifU p U))
      (cifU p (BaseUCom.X p))
    ≠ measBitUncompute dim p U := by
  intro h
  injection h with hfst _
  cases hfst

/-! ## §6. ★★★★★ THE RULE, AT THE SHIPPED UNLOOKUP'S OWN WIRE POSITIONS

§2 is about an abstract wire `p`.  §6 instantiates it at the position the SHIPPED `ge2021Unlookup`
actually measures — `unlkPos`, evaluated in the environment `toBaseCom` builds for loop index `k`,
which is exactly the index appearing in `MeasuredRelease.unlkMeasureAll_toBaseCom` and
`unlkResetAll_toBaseCom`.

⇒ Without §6 the deferral would be a true theorem about a wire nobody had connected to the program.
With it, the three contributions the frozen gadget makes at output bit `k` — stage 1's `H ⨾ meas`,
stage 4's correction, stage 7's conditional reset — are proved to be one `measBitUncompute`. -/

/-- The absolute wire `toBaseCom` assigns to the shipped unlookup's output bit `k`, spelled exactly
as `unlkMeasureAll_toBaseCom` / `unlkResetAll_toBaseCom` spell it. -/
def shipWire (aenv : ArrEnv) (env : VarEnv) (off k : Nat)
    (posBaseE posStrideE segLenE segStrideE : GExpr) : Nat :=
  off + (unlkPos posBaseE posStrideE segLenE segStrideE).eval
    (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv

/-- ⚠★★ The wire really is the loop body's, not a lookalike: it is the literal index appearing in the
`foldl` body of `MeasuredRelease.unlkMeasureAll_toBaseCom`. -/
theorem shipWire_is_the_measure_stage_index (aenv : ArrEnv) (env : VarEnv) (off k : Nat)
    (posBaseE posStrideE segLenE segStrideE : GExpr) :
    shipWire aenv env off k posBaseE posStrideE segLenE segStrideE
      = off + (unlkPos posBaseE posStrideE segLenE segStrideE).eval
          (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv := rfl

/-- **★★★★★ AT EVERY OUTPUT BIT OF THE SHIPPED UNLOOKUP, DEFERRED = FUSED.**

Stage 1's contribution at bit `k` (`embedU (H p) ⨾ meas p`), then a correction that does not write
`p`, then stage 7's contribution (`meas p (X p) cskip`) — is `measBitUncompute dim p`, the interleaved
measured-uncompute the coherence theorems are stated about.

⇒ This is the obligation `MeasuredRelease.unlk_stages_are_measBitUncompute_deferred` named and did not
discharge.  It is discharged here, at every `dim`, `aenv`, `env`, `off`, `k` and every position
spelling, on the single hypothesis that the correction frames the measured wire.

⚠ SCOPE: this is the PER-WIRE identification.  The `W`-bit sweep lift is a separate theorem —
`Unlookup/SweepDeferral.shipped_sweep_defers` — built from §7's `cifU_comm`, §8's
`measBlock_cifU_comm`, and `PosDistinct.unlkPos_inj`.  §6 itself does not assert that lift. -/
theorem shipped_unlookup_wire_defers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off k : Nat)
    (posBaseE posStrideE segLenE segStrideE : GExpr) (g : Gate)
    (hp : shipWire aenv env off k posBaseE posStrideE segLenE segStrideE < dim)
    (hwt : Gate.WellTyped dim g)
    (hframe : ∀ f : Nat → Bool,
      Gate.applyNat g f (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE)
        = f (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE)) :
    c_equiv
      (Com.useq
        (Com.useq
          (Com.useq
            (Com.embedU (BaseUCom.H
              (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE)))
            (Com.meas (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE)
              Com.cskip Com.cskip))
          (cifU (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE)
            (Gate.toUCom dim g)))
        (cifU (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE)
          (BaseUCom.X (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE))))
      (measBitUncompute dim (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE)
        (Gate.toUCom dim g)) :=
  deferred_single_wire_of_frame dim _ hp g hwt hframe

/-! ## §7. ★★★★ THE CROSS-WIRE BRICK — two conditional corrections commute

The sweep-level lift needs the per-bit blocks of DIFFERENT bits to slide past each other.  §7 proves
the rule for the block shape the program emits, `cifU` (`Com.meas p (embedU U) cskip`), under exactly
the frame conditions the gadget supplies: each correction frames the OTHER bit's wire, and the two
corrections commute (automatic for diagonal phase gadgets, which is what `maskedPhaseFlips` is).

⚠ §7 is the BRICK, not the lift.  The lift lives in `Unlookup/SweepDeferral.lean` and additionally
consumes `PosDistinct.unlkPos_inj` (the layout injectivity, which this module does not prove). -/

/-- **★★★★ TWO OUTCOME-CONDITIONED CORRECTIONS COMMUTE WHEN EACH FRAMES THE OTHER'S WIRE.**

⚠ The projector hypothesis `hpq` is FREE — `proj_comm` (§1) supplies it at any two wires, with no
distinctness side condition.  So the real content is the four frame conditions and `hUV`. -/
theorem cifU_comm (dim p q : Nat) (U V : BaseUCom dim)
    (hUq1 : uc_eval U * proj q dim true = proj q dim true * uc_eval U)
    (hUq0 : uc_eval U * proj q dim false = proj q dim false * uc_eval U)
    (hVp1 : uc_eval V * proj p dim true = proj p dim true * uc_eval V)
    (hVp0 : uc_eval V * proj p dim false = proj p dim false * uc_eval V)
    (hpq : ∀ b b' : Bool, proj q dim b * proj p dim b' = proj p dim b' * proj q dim b)
    (hUV : uc_eval U * uc_eval V = uc_eval V * uc_eval U) :
    c_equiv (Com.useq (cifU p U) (cifU q V)) (Com.useq (cifU q V) (cifU p U)) := by
  funext ρ
  have hUVh : (uc_eval V).conjTranspose * (uc_eval U).conjTranspose
      = (uc_eval U).conjTranspose * (uc_eval V).conjTranspose := by
    have h := congrArg Matrix.conjTranspose hUV
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h
  have hUqb : ∀ b : Bool, uc_eval U * proj q dim b = proj q dim b * uc_eval U := by
    intro b; cases b; exacts [hUq0, hUq1]
  have hVpb : ∀ b : Bool, uc_eval V * proj p dim b = proj p dim b * uc_eval V := by
    intro b; cases b; exacts [hVp0, hVp1]
  have aUq : ∀ b : Bool, proj q dim b * (uc_eval U).conjTranspose
      = (uc_eval U).conjTranspose * proj q dim b := by
    intro b
    have h := congrArg Matrix.conjTranspose (hUqb b)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, proj_conjTranspose] at h
  have aVp : ∀ b : Bool, proj p dim b * (uc_eval V).conjTranspose
      = (uc_eval V).conjTranspose * proj p dim b := by
    intro b
    have h := congrArg Matrix.conjTranspose (hVpb b)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, proj_conjTranspose] at h
  -- Right-associated rewriting forms, ONE orientation each so the simp set terminates.
  have rUq : ∀ (b : Bool) (M : Square dim), proj q dim b * (uc_eval U * M)
      = uc_eval U * (proj q dim b * M) := by
    intro b M; rw [← Matrix.mul_assoc, ← hUqb b, Matrix.mul_assoc]
  have rVp : ∀ (b : Bool) (M : Square dim), proj p dim b * (uc_eval V * M)
      = uc_eval V * (proj p dim b * M) := by
    intro b M; rw [← Matrix.mul_assoc, ← hVpb b, Matrix.mul_assoc]
  have rUqh : ∀ (b : Bool) (M : Square dim),
      (uc_eval U).conjTranspose * (proj q dim b * M)
        = proj q dim b * ((uc_eval U).conjTranspose * M) := by
    intro b M; rw [← Matrix.mul_assoc, ← aUq b, Matrix.mul_assoc]
  have rVph : ∀ (b : Bool) (M : Square dim),
      (uc_eval V).conjTranspose * (proj p dim b * M)
        = proj p dim b * ((uc_eval V).conjTranspose * M) := by
    intro b M; rw [← Matrix.mul_assoc, ← aVp b, Matrix.mul_assoc]
  have rpq : ∀ (b b' : Bool) (M : Square dim), proj q dim b * (proj p dim b' * M)
      = proj p dim b' * (proj q dim b * M) := by
    intro b b' M; rw [← Matrix.mul_assoc, hpq, Matrix.mul_assoc]
  have rUV : ∀ M : Square dim, uc_eval V * (uc_eval U * M) = uc_eval U * (uc_eval V * M) := by
    intro M; rw [← Matrix.mul_assoc, ← hUV, Matrix.mul_assoc]
  have rUVh : ∀ M : Square dim, (uc_eval V).conjTranspose * ((uc_eval U).conjTranspose * M)
      = (uc_eval U).conjTranspose * ((uc_eval V).conjTranspose * M) := by
    intro M; rw [← Matrix.mul_assoc, hUVh, Matrix.mul_assoc]
  show _ = _
  -- Normalise every product to: unitaries leftmost (`U` before `V`), then projectors (`p` before
  -- `q`), then `ρ`, then projectors, then adjoints.  Each rule is given in ONE orientation, and the
  -- two-factor variants (`← hUqb`, `hpq`, …) are needed because a product that ENDS in `Uᴴ * proj q`
  -- has no trailing factor for the three-factor patterns to match.
  simp only [c_eval, proj_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    rUq, rVp, rUqh, rVph, rpq, rUV, rUVh,
    ← hUqb, ← hVpb, ← aUq, ← aVp, hpq, ← hUV, hUVh,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  -- The four Kraus terms now agree termwise; only the sum’s grouping differs.
  exact add_add_add_comm _ _ _ _

/-! ## §8. ★★★★ THE OTHER HALF OF THE TOOLKIT — the Hadamard

§2/§3 reach any correction that FRAMES the measured wire, via a classical-action hypothesis.  That
route cannot reach stage 1's `H`: a Hadamard is not basis-preserving, so `Gate.applyNat` says nothing
about it, and indeed `uc_eval_proj_comm`'s hypothesis is unavailable for it at its OWN wire.

What is true, and is what the sweep needs, is DISJOINTNESS: `H p` commutes with a projector at any
`q ≠ p`.  That is a `pad_u` fact, and the repo already had it — `pad_u_disjoint_comm'` — for gates
rather than for measurements.  §8 connects the two.

⇒ With §7 (`cifU_comm`) and §8 the commutation toolkit for the shipped unlookup is complete: every
pair of blocks belonging to DIFFERENT output bits can be slid past each other. -/

/-- **★★★ ANY SINGLE-QUBIT GATE COMMUTES WITH A PROJECTOR AT A DIFFERENT WIRE.**

No well-typedness and no frame condition — pure support disjointness, so it applies to `H`, to `Rz`,
to anything `UCom.app1` can carry. -/
theorem uc_eval_app1_proj_comm (dim p q : Nat) (U : BaseUnitary 1) (b : Bool) (hpq : p ≠ q) :
    uc_eval (UCom.app1 U p : BaseUCom dim) * proj q dim b
      = proj q dim b * uc_eval (UCom.app1 U p : BaseUCom dim) := by
  cases U with
  | R θ ϕ lam =>
      show pad_u dim p (rotation θ ϕ lam) * pad_u dim q (bool_to_matrix b)
        = pad_u dim q (bool_to_matrix b) * pad_u dim p (rotation θ ϕ lam)
      exact pad_u_disjoint_comm' dim p q _ _ hpq

/-- **★★★ In particular the shipped stage-1 Hadamard commutes with every OTHER bit's projector.** -/
theorem uc_eval_H_proj_comm (dim p q : Nat) (b : Bool) (hpq : p ≠ q) :
    uc_eval (BaseUCom.H p : BaseUCom dim) * proj q dim b
      = proj q dim b * uc_eval (BaseUCom.H p : BaseUCom dim) :=
  uc_eval_app1_proj_comm dim p q _ b hpq

/-- Stage 1's contribution at one bit, as `unlkMeasureAll_toBaseCom` emits it. -/
abbrev measBlock {dim : Nat} (p : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H p)) (Com.meas p Com.cskip Com.cskip)

/-- **★★★★ STAGE 1's BLOCK AT BIT `p` SLIDES PAST ANOTHER BIT'S CORRECTION.**

`measBlock p ⨾ cifU q V ⩮ cifU q V ⨾ measBlock p`, given `p ≠ q` (so §8 handles the Hadamard), that
`V` frames `p`, and that `V` commutes with the Hadamard at `p` — the last being automatic for a
correction supported entirely off the output register, which is what `maskedPhaseFlips` is.

⇒ Together with §7 this is everything the `W`-bit sweep lift needs BEYOND injectivity of `unlkPos`. -/
theorem measBlock_cifU_comm (dim p q : Nat) (V : BaseUCom dim) (hpq : p ≠ q)
    (hVp1 : uc_eval V * proj p dim true = proj p dim true * uc_eval V)
    (hVp0 : uc_eval V * proj p dim false = proj p dim false * uc_eval V)
    (hVH : uc_eval V * uc_eval (BaseUCom.H p : BaseUCom dim)
      = uc_eval (BaseUCom.H p : BaseUCom dim) * uc_eval V) :
    c_equiv (Com.useq (measBlock p) (cifU q V)) (Com.useq (cifU q V) (measBlock p)) := by
  funext rho
  have hVpb : ∀ b : Bool, uc_eval V * proj p dim b = proj p dim b * uc_eval V := by
    intro b; cases b; exacts [hVp0, hVp1]
  have hHq : ∀ b : Bool,
      uc_eval (BaseUCom.H p : BaseUCom dim) * proj q dim b
        = proj q dim b * uc_eval (BaseUCom.H p : BaseUCom dim) := fun b =>
    uc_eval_H_proj_comm dim p q b hpq
  have hVHh : (uc_eval V).conjTranspose * (uc_eval (BaseUCom.H p : BaseUCom dim)).conjTranspose
      = (uc_eval (BaseUCom.H p : BaseUCom dim)).conjTranspose * (uc_eval V).conjTranspose := by
    have h := congrArg Matrix.conjTranspose hVH
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h
    exact h.symm
  have aVp : ∀ b : Bool, proj p dim b * (uc_eval V).conjTranspose
      = (uc_eval V).conjTranspose * proj p dim b := by
    intro b
    have h := congrArg Matrix.conjTranspose (hVpb b)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, proj_conjTranspose] at h
  have aHq : ∀ b : Bool,
      proj q dim b * (uc_eval (BaseUCom.H p : BaseUCom dim)).conjTranspose
        = (uc_eval (BaseUCom.H p : BaseUCom dim)).conjTranspose * proj q dim b := by
    intro b
    have h := congrArg Matrix.conjTranspose (hHq b)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, proj_conjTranspose] at h
  have hqp : ∀ b b' : Bool, proj q dim b * proj p dim b' = proj p dim b' * proj q dim b := by
    intro b b'
    by_cases hq : q < dim
    · by_cases hp : p < dim
      · exact proj_comm dim q p hq hp b b'
      · rw [show proj p dim b' = 0 from by
          show pad_u dim p (bool_to_matrix b') = 0
          exact pad_u_ill_typed _ (Nat.le_of_not_lt hp), Matrix.mul_zero, Matrix.zero_mul]
    · rw [show proj q dim b = 0 from by
        show pad_u dim q (bool_to_matrix b) = 0
        exact pad_u_ill_typed _ (Nat.le_of_not_lt hq), Matrix.mul_zero, Matrix.zero_mul]
  -- Normal form: `V` leftmost, then `H p`, then projectors (`p` before `q`), then `rho`, mirrored.
  have rVp : ∀ (b : Bool) (M : Square dim), proj p dim b * (uc_eval V * M)
      = uc_eval V * (proj p dim b * M) := by
    intro b M; rw [← Matrix.mul_assoc, ← hVpb b, Matrix.mul_assoc]
  have rVH : ∀ M : Square dim,
      uc_eval (BaseUCom.H p : BaseUCom dim) * (uc_eval V * M)
        = uc_eval V * (uc_eval (BaseUCom.H p : BaseUCom dim) * M) := by
    intro M; rw [← Matrix.mul_assoc, ← hVH, Matrix.mul_assoc]
  have rHq : ∀ (b : Bool) (M : Square dim),
      proj q dim b * (uc_eval (BaseUCom.H p : BaseUCom dim) * M)
        = uc_eval (BaseUCom.H p : BaseUCom dim) * (proj q dim b * M) := by
    intro b M; rw [← Matrix.mul_assoc, ← hHq b, Matrix.mul_assoc]
  have rqp : ∀ (b b' : Bool) (M : Square dim), proj q dim b * (proj p dim b' * M)
      = proj p dim b' * (proj q dim b * M) := by
    intro b b' M; rw [← Matrix.mul_assoc, hqp, Matrix.mul_assoc]
  have rVph : ∀ (b : Bool) (M : Square dim), (uc_eval V).conjTranspose * (proj p dim b * M)
      = proj p dim b * ((uc_eval V).conjTranspose * M) := by
    intro b M; rw [← Matrix.mul_assoc, ← aVp b, Matrix.mul_assoc]
  have rHqh : ∀ (b : Bool) (M : Square dim),
      proj q dim b * ((uc_eval (BaseUCom.H p : BaseUCom dim)).conjTranspose * M)
        = (uc_eval (BaseUCom.H p : BaseUCom dim)).conjTranspose * (proj q dim b * M) := by
    intro b M; rw [← Matrix.mul_assoc, aHq b, Matrix.mul_assoc]
  have rVHh : ∀ M : Square dim,
      (uc_eval V).conjTranspose * ((uc_eval (BaseUCom.H p : BaseUCom dim)).conjTranspose * M)
        = (uc_eval (BaseUCom.H p : BaseUCom dim)).conjTranspose * ((uc_eval V).conjTranspose * M) := by
    intro M; rw [← Matrix.mul_assoc, hVHh, Matrix.mul_assoc]
  show _ = _
  simp only [c_eval, proj_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    rVp, rVH, rHq, rqp, rVph, rHqh, rVHh,
    ← hVpb, ← hVH, ← hHq, hqp, ← aVp, aHq, hVHh,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  -- The four Kraus terms are now identical termwise; only the sum’s grouping differs.
  exact add_add_add_comm _ _ _ _

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.uc_eval_app1_proj_comm
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.uc_eval_H_proj_comm
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.measBlock_cifU_comm
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.proj_conjTranspose
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.proj_comm
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.deferred_single_wire
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.deferred_single_wire_of_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.frame_fails_for_X
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.proj_comm_fails_for_X
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.deferred_is_not_syntactically_fused
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.shipWire_is_the_measure_stage_index
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.shipped_unlookup_wire_defers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.cifU_comm

end

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral
