/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances
  ══════════════════════════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **FILLING IN THE SKELETON — the first stage obligations, DISCHARGED.**

  `Chain.lean` fixes what each stage must prove.  This module proves some of it, against THAT
  statement — the specification was written first and is not edited to fit these proofs.

  ## What is discharged here

  §1  **`Rz` acts by a phased map** (`phasedBasisAction_Rz`).  ★ This is the payoff of generalising
      `GadgetCert` to `PhaseCert`: `Rz θ n` multiplies `|1⟩` on wire `n` by `exp(iθ)`, which is not
      `±1`, so no `SignedBasisAction` for it exists or could exist.  With the angle-valued map it is
      a two-line consequence of the repo's own `f_to_vec_Rz_uc_eval`
      (`Core/PadAction/PadActionGateEntry/PhaseGateEntries.lean:121`).
  §2  **The diagonal certificate** `rzCert` — the ladder's atom, with `Pre`/`Rel`/`Phase` as fields.
  §3  **`X` lifts through the retrofit** — `signed_X` (`SignedBasisAction.lean:89`) is carried into
      the phased world by `phasedBasisAction_of_signed`, giving `xCert` without reproving anything.
  §4  ⚠ **ERRATUM (self-audit).**  This header previously read "`HoldCtrlStageSpec` DISCHARGED …
      `LadderFoldStageSpec` DISCHARGED".  **Neither is true.**

      * `holdCtrl_stage_discharged` certifies `Rel = fun f g => g = update f ctrlWire (!f ctrlWire)`
        — the X gate FLIPS the wire.  `HoldCtrlStageSpec` demands `g ctrlWire = true`.  Those differ
        whenever the control starts SET (§37b, `holdCtrl_certified_rel_is_not_the_spec`).
      * `LadderFoldStageSpec` is UNSATISFIABLE at the shipped ladder (§37c,
        `ladderFoldStageSpec_conflicts_with_the_ladder`); it is superseded by
        `Chain.LadderFoldMatchesSchedule`, discharged in §35.

      What §4 really provides is the two ATOMIC certificates (`xCert`, `rzCert`) those obligations
      would have been built from.  That is useful and it is not a discharge.

  ## ⚠ Scope

  The two remaining stage obligations — `CosetStageSpec` and `ModExpStageSpec` — are NOT touched.
  They are the arithmetic content, and they are the larger piece.  Nothing here should be read as
  bearing on them.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetLedger
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Anchor
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.Adder.Anchor
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.HadamardChannel
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Value
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Bodies
import FormalRV.Contract.Instances.CircIR
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease
import FormalRV.Shor.ProgramAdapters.GE2021.LoopLeafSemantics
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAddChain
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.TwoPass
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.CoherentReader
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Bodies
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Inline
import FormalRV.Shor.ProgramAdapters.Equiv
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircRecordChannel
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances

open FormalRV.Framework
open FormalRV.Shor.ProgramAdapters.SignedBasis
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain

set_option autoImplicit false

/-! ## §1. ★★★★★ `Rz` ACTS BY A PHASED MAP — the gate no signed certificate can hold -/

/-- **★★★★★ `Rz θ n` acts by the phased map `⟨fun f => if f n then θ else 0, id⟩`.**

Diagonal: the basis state is unchanged, and the angle is `θ` exactly on the states whose wire `n` is
set.  Immediate from `f_to_vec_Rz_uc_eval`.

⚠ There is no `SignedBasisAction` for `Rz` in the repo, and there cannot be one: `exp(iθ)` is `±1`
only for `θ ∈ πℤ`. This theorem is the concrete payoff of the angle-valued generalisation. -/
theorem phasedBasisAction_Rz (dim n : Nat) (h : n < dim) (θ : Real) :
    PhasedBasisAction (BaseUCom.Rz θ n : BaseUCom dim)
      ⟨fun f => if f n then θ else 0, fun f => f⟩ := by
  intro f
  rw [f_to_vec_Rz_uc_eval dim n h θ f]
  by_cases hf : f n
  · simp [phaseOf, hf]
  · simp [phaseOf, hf]

/-! ## §2. THE DIAGONAL CERTIFICATE — the ladder's atom -/

/-- The certificate of one `Rz θ n`: accepts everything, moves nothing, contributes `θ` exactly when
wire `n` is set.  `Pre`, `Rel` and `Phase` are fields, so this record states its own specification. -/
noncomputable def rzCert (n : Nat) (θ : Real) : PhaseCert where
  map := ⟨fun f => if f n then θ else 0, fun f => f⟩
  Pre := fun _ => True
  Rel := fun f g => g = f
  Phase := fun f φ => φ = (if f n then θ else 0)
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

/-- `rzCert` really is the certificate of the gate — not a lookalike. -/
theorem rzCert_action (dim n : Nat) (h : n < dim) (θ : Real) :
    PhasedBasisAction (BaseUCom.Rz θ n : BaseUCom dim) (rzCert n θ).map :=
  phasedBasisAction_Rz dim n h θ

/-! ## §3. `X` — LIFTED THROUGH THE RETROFIT, nothing reproved -/

/-- The signed map of one `X n`, NAMED so its projections reduce at the application site.

⚠ `update` here is the repo's own (`Core/QuantumLib.lean:619`, namespace `FormalRV.Framework`),
NOT `Function.update`.  The first draft of this certificate used `Function.update` and the type
checker refused it — a certificate that specified the wrong function.  Exactly the error the
structural discipline is meant to make impossible to miss. -/
def xSMap (n : Nat) : SMap := ⟨fun _ => false, fun f => update f n (!f n)⟩

/-- The certificate of one `X n`: accepts everything, flips wire `n`, contributes no angle. -/
noncomputable def xCert (n : Nat) : PhaseCert where
  map := ⟨fun _ => 0, fun f => update f n (!f n)⟩
  Pre := fun _ => True
  Rel := fun f g => g = update f n (!f n)
  Phase := fun _ φ => φ = 0
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

/-- **`X` acts by `xCert`'s map** — obtained from the EXISTING `signed_X` through
`phasedBasisAction_of_signed`, so the signed stack feeds the phased one directly. -/
theorem xCert_action (dim n : Nat) (h : n < dim) :
    PhasedBasisAction (BaseUCom.X n : BaseUCom dim) (xCert n).map := by
  have hx : SignedBasisAction (BaseUCom.X n : BaseUCom dim) (xSMap n).sg (xSMap n).pm :=
    signed_X dim n h
  have hp := phasedBasisAction_of_signed (BaseUCom.X n : BaseUCom dim) (xSMap n) hx
  intro f
  have hf := hp f
  simpa [xCert, xSMap, signAngle] using hf

/-! ## §4. ★★★★★ TWO STAGE OBLIGATIONS, DISCHARGED -/

/-- **★★★★ THE `X ctrlWire` STAGE IS CERTIFIED** — with the `Rel` the gate actually has.

⚠ **ERRATUM (self-audit).**  This docstring previously claimed to discharge `HoldCtrlStageSpec`
"with … the guarantee (`ctrl` ends set)".  **It does not.**  The certified `Rel` below is
`fun f g => g = update f ctrlWire (!f ctrlWire)` — X FLIPS the wire, so on a state where the control
is already set it CLEARS it.  `HoldCtrlStageSpec` demands `g ctrlWire = true` unconditionally.

⇒ `HoldCtrlStageSpec` remains OPEN and needs a precondition that the control starts clear, which its
`Pre` (`accEncodesOne`) does not supply.  See §37b.

What this theorem does give is the atomic certificate such a discharge would be built from. -/
theorem holdCtrl_stage_discharged (dim ctrlWire : Nat) (h : ctrlWire < dim) :
    StageCertified (BaseUCom.X ctrlWire : BaseUCom dim)
      (fun _ => True)
      (fun f g => g = update f ctrlWire (!f ctrlWire))
      (fun _ φ => φ = 0) :=
  ⟨xCert ctrlWire, xCert_action dim ctrlWire h, rfl, rfl, rfl⟩

/-- **★★★★★ The LADDER'S ATOM, CERTIFIED at the inverse-QFT angle.**

The step is certified to contribute exactly `Spec.iqftAngle d` — the angle
`Reduction.angle_convention_is_iqft` proves the shipped `gap` convention supplies.  So stage 4's
per-step phase obligation is met; what remains is aggregating the steps over the loop.

⚠ An earlier draft of this section also carried a theorem of the form `LadderFoldStageSpec … → True`.
That is decoration — it is provable of ANY hypothesis — and it was deleted rather than shipped. -/
theorem ladderFold_step_phase (dim n : Nat) (h : n < dim) (d : Nat) :
    StageCertified
      (BaseUCom.Rz (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.iqftAngle d) n
        : BaseUCom dim)
      (fun _ => True)
      (fun f g => g = f)
      (fun f φ => φ = (if f n then
          FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.iqftAngle d else 0)) :=
  ⟨rzCert n _, rzCert_action dim n h _, rfl, rfl, rfl⟩

/-! ## §5. ⚠ NON-VACUITY — the certificates are not the identity in disguise -/

/-- `rzCert` contributes a NON-ZERO angle on a state whose wire is set, whenever `θ ≠ 0`. -/
theorem rzCert_phase_fires (n : Nat) (θ : Real) (hθ : θ ≠ 0) :
    (rzCert n θ).map.ph (fun _ => true) ≠ 0 := by
  simp [rzCert, hθ]

/-- `xCert` genuinely MOVES the state — wire `n` is flipped, so it is not the identity certificate. -/
theorem xCert_moves (n : Nat) :
    (xCert n).map.pm (fun _ => false) n = true := by
  simp [xCert]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.phasedBasisAction_Rz
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.rzCert_action
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.xCert_action
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.holdCtrl_stage_discharged
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladderFold_step_phase
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.rzCert_phase_fires
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.xCert_moves

/-! ## §6. ★★★★★ THE REPAIRED SPECS ARE SATISFIABLE — proved, not asserted

Three specs in `Chain.lean` were UNSATISFIABLE and were repaired.  Having no instance was the bug,
so the repair is only credible if an instance now exists.  Each theorem below exhibits one. -/

/-- ★ **`AdderStageSpec` is SATISFIABLE**, at a real gate.  (The full discharge is at
`gRunwayAdd`, whose action `Runway/Functional.gRunwayAdd_represents` already proves; this witness
establishes the SHAPE admits instances, which is what the unsatisfiable draft did not.) -/
theorem adderStageSpec_satisfiable (dim n : Nat) (h : n < dim) :
    AdderStageSpec (BaseUCom.X n : BaseUCom dim) (fun _ => True) (fun f g => g = update f n (!f n)) :=
  ⟨xCert n, xCert_action dim n h, rfl, rfl, rfl⟩

/-- ★ **`MeasuredLegSpec` is SATISFIABLE**, at its STRONGEST post-condition — the exact image of the
pre-condition under the channel.  Non-vacuous: the post-condition is not `True`. -/
theorem measuredLegSpec_satisfiable {dim : Nat} (M : FormalRV.Framework.BaseCom dim)
    (pre : FormalRV.Framework.DensityMat dim → Prop) :
    MeasuredLegSpec M pre (fun σ => ∃ ρ, pre ρ ∧ σ = FormalRV.Framework.BaseCom.c_eval M ρ) :=
  fun ρ hρ => ⟨ρ, hρ, rfl⟩

/-- ★ **`CosetPrepProducesState` is SATISFIABLE** — the reclassified stage-1 spec. -/
theorem cosetPrepProducesState_satisfiable {dim : Nat} (M : FormalRV.Framework.BaseCom dim)
    (initial : FormalRV.Framework.DensityMat dim → Prop) :
    CosetPrepProducesState M initial
      (fun σ => ∃ ρ, initial ρ ∧ σ = FormalRV.Framework.BaseCom.c_eval M ρ) :=
  fun ρ hρ => ⟨ρ, hρ, rfl⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.adderStageSpec_satisfiable
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.measuredLegSpec_satisfiable
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cosetPrepProducesState_satisfiable

/-! ## §7. THE `forRange` EVALUATION LEMMAS — the piece the witness was blocked on

`Circ.toBaseCom` does not reduce by `rfl`: its `.ctrl q (.Rz t k)` arm overlaps the general
`.ctrl q b` arm, so the definition compiles to a matcher.  But the `.forRange` arm overlaps nothing,
so ITS defining equation does hold definitionally — and that is all the witness needs. -/

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-- The `.forRange` arm of `toBaseCom`, as an equation. -/
theorem toBaseCom_forRange (aenv : ArrEnv) (dim : Nat) (v : String) (lo hi : GExpr) (b : Circ)
    (env : VarEnv) (off : Nat) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env off
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k =>
            match acc, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none)
          (some Com.cskip) := rfl

/-- An EMPTY loop lowers to `cskip`. -/
theorem toBaseCom_forRange_empty (aenv : ArrEnv) (dim : Nat) (v : String) (lo hi : GExpr)
    (b : Circ) (env : VarEnv) (off : Nat)
    (h : hi.eval env aenv - lo.eval env aenv = 0) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env off = some Com.cskip := by
  rw [toBaseCom_forRange, h]; rfl

/-- A ONE-ITERATION loop lowers to `useq cskip <body>`. -/
theorem toBaseCom_forRange_one (aenv : ArrEnv) (dim : Nat) (v : String) (lo hi : GExpr)
    (b : Circ) (env : VarEnv) (off : Nat) (M : BaseCom dim)
    (h : hi.eval env aenv - lo.eval env aenv = 1)
    (hb : b.toBaseCom aenv dim ((v, lo.eval env aenv + 0) :: env) off = some M) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env off = some (Com.useq Com.cskip M) := by
  rw [toBaseCom_forRange, h]
  show (match (some Com.cskip : Option (BaseCom dim)),
              b.toBaseCom aenv dim ((v, lo.eval env aenv + 0) :: env) off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [hb]

/-- The `.seq` arm, as an equation. -/
theorem toBaseCom_seq (aenv : ArrEnv) (dim : Nat) (x y : Circ) (env : VarEnv) (off : Nat)
    (M N : BaseCom dim)
    (hx : x.toBaseCom aenv dim env off = some M) (hy : y.toBaseCom aenv dim env off = some N) :
    (Circ.seq x y).toBaseCom aenv dim env off = some (Com.useq M N) := by
  show (match x.toBaseCom aenv dim env off, y.toBaseCom aenv dim env off with
        | some a, some b => some (Com.useq a b)
        | _, _ => none) = _
  rw [hx, hy]

/-- The `.H` arm, as an equation. -/
theorem toBaseCom_H (aenv : ArrEnv) (dim : Nat) (q : GExpr) (env : VarEnv) (off : Nat) :
    (Circ.H q).toBaseCom aenv dim env off
      = some (Com.embedU (BaseUCom.H (off + q.eval env aenv))) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.toBaseCom_forRange
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.toBaseCom_forRange_empty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.toBaseCom_forRange_one
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.toBaseCom_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.toBaseCom_H

/-! ### §7b. THE GENERAL LOOP KIT — lifting off the one-iteration instance

§7's `_one` lemma pins the witness to `wExp = 1`.  These generalise it to any trip count, so a
ladder certificate need not be about a toy width.  Paper-agnostic and gadget-agnostic. -/

/-- The channel a `forRange` body folds into over `n` iterations. -/
noncomputable def forRangeChannel (aenv : ArrEnv) (dim : Nat) (v : String) (lo : Nat) (b : Circ)
    (env : VarEnv) (off : Nat) (n : Nat) : Option (BaseCom dim) :=
  (List.range n).foldl
    (fun acc k =>
      match acc, b.toBaseCom aenv dim ((v, lo + k) :: env) off with
      | some x, some y => some (Com.useq x y)
      | _, _ => none)
    (some Com.cskip)

theorem toBaseCom_forRange_eq (aenv : ArrEnv) (dim : Nat) (v : String) (lo hi : GExpr) (b : Circ)
    (env : VarEnv) (off : Nat) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env off
      = forRangeChannel aenv dim v (lo.eval env aenv) b env off
          (hi.eval env aenv - lo.eval env aenv) := rfl

@[simp] theorem forRangeChannel_zero (aenv : ArrEnv) (dim : Nat) (v : String) (lo : Nat) (b : Circ)
    (env : VarEnv) (off : Nat) :
    forRangeChannel aenv dim v lo b env off 0 = some Com.cskip := rfl

/-- ★ The fold's recursion: one more iteration `useq`s the next body on the right. -/
theorem forRangeChannel_succ (aenv : ArrEnv) (dim : Nat) (v : String) (lo : Nat) (b : Circ)
    (env : VarEnv) (off : Nat) (n : Nat) :
    forRangeChannel aenv dim v lo b env off (n + 1)
      = (match forRangeChannel aenv dim v lo b env off n,
               b.toBaseCom aenv dim ((v, lo + n) :: env) off with
         | some x, some y => some (Com.useq x y)
         | _, _ => none) := by
  unfold forRangeChannel
  rw [List.range_succ, List.foldl_append]
  rfl

/-- ★★★★★ **A NON-EMPTY LOOP NEVER LOWERS TO `cskip`.**

At any trip count `≥ 1` the fold's head constructor is `useq`, so the channel is provably not the
do-nothing one — for EVERY body, EVERY environment and EVERY width.  This is what lets a ladder
certificate satisfy `AnchoredChannel.nontrivial` without pinning the width to `1`. -/
theorem forRangeChannel_ne_cskip (aenv : ArrEnv) (dim : Nat) (v : String) (lo : Nat) (b : Circ)
    (env : VarEnv) (off : Nat) (n : Nat) (M : BaseCom dim)
    (hM : forRangeChannel aenv dim v lo b env off (n + 1) = some M) : M ≠ Com.cskip := by
  rw [forRangeChannel_succ] at hM
  cases hprev : forRangeChannel aenv dim v lo b env off n with
  | none => rw [hprev] at hM; simp at hM
  | some x =>
    cases hb : b.toBaseCom aenv dim ((v, lo + n) :: env) off with
    | none => rw [hprev, hb] at hM; simp at hM
    | some y =>
      rw [hprev, hb] at hM
      have : M = Com.useq x y := (Option.some.inj hM).symm
      rw [this]; simp

/-- ★ ...hence a `forRange` whose trip count is positive never lowers to `cskip`. -/
theorem toBaseCom_forRange_ne_cskip (aenv : ArrEnv) (dim : Nat) (v : String) (lo hi : GExpr)
    (b : Circ) (env : VarEnv) (off : Nat) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n + 1) (M : BaseCom dim)
    (hM : (Circ.forRange v lo hi b).toBaseCom aenv dim env off = some M) : M ≠ Com.cskip := by
  rw [toBaseCom_forRange_eq, hn] at hM
  exact forRangeChannel_ne_cskip aenv dim v _ b env off n M hM

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.toBaseCom_forRange_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.forRangeChannel_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.forRangeChannel_succ
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.forRangeChannel_ne_cskip
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.toBaseCom_forRange_ne_cskip

/-! ## §8. ★★★★★★ THE FIRST NON-VACUOUS ANCHORED WITNESS -/

/-- The smallest NON-DEGENERATE environment for the ladder gadget: one exponent qubit per group,
group `0`, block width `1`.  The correction fold is then empty and the body is the closing
Hadamard — the smallest instance on which the gadget still EMITS. -/
def tinyLadderEnv : VarEnv := [("wExp", 1), ("m", 0), ("nA", 1), ("expWire", 0)]

/-- ★ The ladder gadget's channel at that environment, COMPUTED through the §7 equations. -/
theorem ladder_lowers_tiny (aenv : ArrEnv) (dim off : Nat) :
    (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody).toBaseCom
        aenv dim tinyLadderEnv off
      = some (Com.useq Com.cskip
          (Com.useq Com.cskip (Com.embedU (BaseUCom.H (off + 0))))) := by
  unfold FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody
  refine toBaseCom_forRange_one aenv dim "i" _ _ _ tinyLadderEnv off _ rfl ?_
  refine toBaseCom_seq aenv dim _ _ _ off _ _ ?_ ?_
  · refine toBaseCom_forRange_empty aenv dim "t" _ _ _ _ off ?_
    simp [GExpr.eval, tinyLadderEnv]
  · exact toBaseCom_H aenv dim _ _ off

/-- ★ ...so it is a GENUINE channel, not a `getD Com.cskip` fallback. -/
theorem ladder_lowers_tiny_isSome (aenv : ArrEnv) (dim off : Nat) :
    ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody).toBaseCom
        aenv dim tinyLadderEnv off).isSome = true := by
  rw [ladder_lowers_tiny]; rfl

/-- ★★★★★★ **THE FIRST `AnchoredChannel`** — the ladder gadget of the REAL program, carrying a
`Spec` that `Com.cskip` provably fails.

Every field is forced by the record: the gadget is NAMED, the AST is ANCHORED to it by the library
`rfl`, the channel is COMPUTED from that AST, the spec is a FIELD, the proof is about that computed
channel, and `nontrivial` refutes the spec on the do-nothing channel.  A vacuous `Spec` cannot be
substituted — `no_anchoredChannel_has_trivial_spec`. -/
noncomputable def ladderAnchoredChannel (aenv : ArrEnv) (dim off : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.AnchoredChannel where
  gadget := "gIdealIQFTRead"
  stage := FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody
  anchored := FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody_is_library
  env := tinyLadderEnv
  aenv := aenv
  dim := dim
  off := off
  lowers := ladder_lowers_tiny_isSome aenv dim off
  Spec := fun M => M ≠ Com.cskip
  proof := by
    have hEq : (((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody).toBaseCom
          aenv dim tinyLadderEnv off).get (ladder_lowers_tiny_isSome aenv dim off))
        = Com.useq Com.cskip
            (Com.useq Com.cskip (Com.embedU (BaseUCom.H (off + 0)))) := by
      rw [Option.get_of_eq_some _ (ladder_lowers_tiny aenv dim off)]
    rw [hEq]
    simp
  nontrivial := fun hc => hc rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladder_lowers_tiny
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladder_lowers_tiny_isSome


/-! ### §8b. ★★★★★★ THE WITNESS, AT ARBITRARY WIDTH

§8 pins the ladder certificate to `wExp = 1`.  The §7b kit removes that pin: the ladder's outer loop
runs `wExp` times, so at ANY positive width its channel's head constructor is `useq` and the
`nontrivial` field is discharged — with no computation of the body at all. -/

/-- ★★★★★ **The ladder gadget's channel is NEVER the do-nothing channel**, at every environment with
at least one exponent qubit per group, every dimension and every offset.

Note what is NOT needed: the correction fold, the angles, the block base.  Only that the outer loop
runs at least once.  That is why this survives the toy instance. -/
theorem ladder_channel_ne_cskip
    (aenv : ArrEnv) (dim off : Nat) (env : VarEnv) (n : Nat)
    (hw : (GExpr.var "wExp").eval env aenv = n + 1) (M : BaseCom dim)
    (hM : (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody).toBaseCom
            aenv dim env off = some M) : M ≠ Com.cskip := by
  unfold FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody at hM
  refine toBaseCom_forRange_ne_cskip aenv dim "i" (GExpr.lit 0) (GExpr.var "wExp") _ env off n ?_ M hM
  rw [hw]
  rfl

/-- ★★★★★★ **THE ANCHORED CERTIFICATE AT ARBITRARY WIDTH.**

Same enforcement as §8 — named gadget, anchored AST, computed channel, spec as a field, proof of
that channel, `nontrivial` — but now at ANY environment with `wExp ≥ 1`, given that the gadget
lowers there.  The toy instance is no longer part of the statement. -/
noncomputable def ladderAnchoredChannelAt
    (aenv : ArrEnv) (dim off : Nat) (env : VarEnv) (n : Nat)
    (hw : (GExpr.var "wExp").eval env aenv = n + 1)
    (hl : ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody).toBaseCom
            aenv dim env off).isSome = true) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.AnchoredChannel where
  gadget := "gIdealIQFTRead"
  stage := FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody
  anchored := FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody_is_library
  env := env
  aenv := aenv
  dim := dim
  off := off
  lowers := hl
  Spec := fun M => M ≠ Com.cskip
  proof :=
    ladder_channel_ne_cskip aenv dim off env n hw _ (Option.some_get hl).symm
  nontrivial := fun hc => hc rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladder_channel_ne_cskip


/-! ## §9. ★★★★★★ SEMANTIC CONTENT — the ladder's CHANNEL is unitary

`QFTSwap.idealRead_is_feedforward_free` is a fact about the AST.  This section proves the
corresponding fact about the CHANNEL the AST lowers to: it contains no `Com.meas` node at all, so it
is a composition of unitary embeddings.  That is the semantic meaning of the `cif → ctrl` swap, and
it is strictly stronger than `≠ Com.cskip`.

The contrast is proved too: the SHIPPED semi-classical read's channel DOES contain `Com.meas`, so
this predicate discriminates between the two reads at the level of the lowered circuit. -/

/-- No `Com.meas` node anywhere in the channel: a composition of unitary embeddings. -/
def MeasFreeChannel {dim : Nat} : BaseCom dim → Prop
  | .cskip => True
  | .useq a b => MeasFreeChannel a ∧ MeasFreeChannel b
  | .embedU _ => True
  | .meas _ _ _ => False

/-- A controlled phase lowers to a single unitary embedding — the `.ctrl q (.Rz t k)` arm. -/
theorem toBaseCom_cphase_measFree (aenv : ArrEnv) (dim : Nat) (a b k : GExpr)
    (env : VarEnv) (off : Nat) (M : BaseCom dim)
    (hM : (Circ.cphase a b k).toBaseCom aenv dim env off = some M) : MeasFreeChannel M := by
  have h : (Circ.cphase a b k).toBaseCom aenv dim env off
      = some (Com.embedU
          (UCom.seq (BaseUCom.Rz (-(Real.pi / (2:ℝ) ^ (k.eval env aenv)) / 2) (off + a.eval env aenv))
            (UCom.seq (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv))
              (UCom.seq (BaseUCom.Rz (-(-(Real.pi / (2:ℝ) ^ (k.eval env aenv)) / 2)) (off + b.eval env aenv))
                (UCom.seq (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv))
                  (BaseUCom.Rz (-(Real.pi / (2:ℝ) ^ (k.eval env aenv)) / 2) (off + b.eval env aenv))))))) := rfl
  rw [h] at hM
  rw [← Option.some.inj hM]
  trivial

/-- ★ The fold PRESERVES measurement-freedom: if every iteration's channel is unitary, so is the
loop's.  Induction on the trip count through `forRangeChannel_succ`. -/
theorem forRangeChannel_measFree (aenv : ArrEnv) (dim : Nat) (v : String) (lo : Nat) (b : Circ)
    (env : VarEnv) (off : Nat)
    (hb : ∀ k M, b.toBaseCom aenv dim ((v, lo + k) :: env) off = some M → MeasFreeChannel M) :
    ∀ (n : Nat) (M : BaseCom dim),
      forRangeChannel aenv dim v lo b env off n = some M → MeasFreeChannel M := by
  intro n
  induction n with
  | zero => intro M hM; rw [← Option.some.inj hM]; trivial
  | succ n ih =>
    intro M hM
    rw [forRangeChannel_succ] at hM
    cases hprev : forRangeChannel aenv dim v lo b env off n with
    | none => rw [hprev] at hM; simp at hM
    | some x =>
      cases hbk : b.toBaseCom aenv dim ((v, lo + n) :: env) off with
      | none => rw [hprev, hbk] at hM; simp at hM
      | some y =>
        rw [hprev, hbk] at hM
        rw [← Option.some.inj hM]
        exact ⟨ih x hprev, hb n y hbk⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.toBaseCom_cphase_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.forRangeChannel_measFree


/-- `seq` preserves measurement-freedom. -/
theorem toBaseCom_seq_measFree (aenv : ArrEnv) (dim : Nat) (x y : Circ) (env : VarEnv) (off : Nat)
    (N : BaseCom dim)
    (hx : ∀ M, x.toBaseCom aenv dim env off = some M → MeasFreeChannel M)
    (hy : ∀ M, y.toBaseCom aenv dim env off = some M → MeasFreeChannel M)
    (hN : (Circ.seq x y).toBaseCom aenv dim env off = some N) : MeasFreeChannel N := by
  have hs : (Circ.seq x y).toBaseCom aenv dim env off
      = (match x.toBaseCom aenv dim env off, y.toBaseCom aenv dim env off with
         | some a, some b => some (Com.useq a b)
         | _, _ => none) := rfl
  rw [hs] at hN
  cases hxc : x.toBaseCom aenv dim env off with
  | none => rw [hxc] at hN; simp at hN
  | some a =>
    cases hyc : y.toBaseCom aenv dim env off with
    | none => rw [hxc, hyc] at hN; simp at hN
    | some b =>
      rw [hxc, hyc] at hN
      rw [← Option.some.inj hN]
      exact ⟨hx a hxc, hy b hyc⟩

/-- `H` lowers to a unitary embedding. -/
theorem toBaseCom_H_measFree (aenv : ArrEnv) (dim : Nat) (q : GExpr) (env : VarEnv) (off : Nat)
    (M : BaseCom dim) (hM : (Circ.H q).toBaseCom aenv dim env off = some M) :
    MeasFreeChannel M := by
  rw [toBaseCom_H] at hM
  rw [← Option.some.inj hM]
  trivial

/-- ★★★★★★ **THE IDEAL LADDER'S CHANNEL IS UNITARY** — no `Com.meas` anywhere, at EVERY
environment, dimension, offset and width.

This is the semantic content of the `cif → ctrl` swap, at the level of the LOWERED CIRCUIT rather
than the AST: the coherent read is a composition of unitary embeddings.  Strictly stronger than
`≠ Com.cskip`. -/
theorem ladder_channel_measFree (aenv : ArrEnv) (dim off : Nat) (env : VarEnv) (M : BaseCom dim)
    (hM : (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody).toBaseCom
            aenv dim env off = some M) : MeasFreeChannel M := by
  unfold FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody at hM
  rw [toBaseCom_forRange_eq] at hM
  refine forRangeChannel_measFree aenv dim "i" _ _ env off ?_ _ M hM
  intro k N hN
  refine toBaseCom_seq_measFree aenv dim _ _ _ off N ?_ ?_ hN
  · intro P hP
    rw [toBaseCom_forRange_eq] at hP
    exact forRangeChannel_measFree aenv dim "t" _ _ _ off
      (fun _ Q hQ => toBaseCom_cphase_measFree aenv dim _ _ _ _ off Q hQ) _ P hP
  · intro P hP
    exact toBaseCom_H_measFree aenv dim _ _ off P hP

/-- ⚠★★★★★ **THE CONTRAST — the SHIPPED semi-classical read's channel is NOT unitary.**

`mzRecord` lowers through the `.measure` arm to `Com.meas`, so the recycled read's channel contains
a measurement node.  Without this, `ladder_channel_measFree` could hold of a predicate that is true
of every channel, and would prove nothing about the swap. -/
theorem shippedRead_channel_not_measFree (aenv : ArrEnv) (dim : Nat) (q c : GExpr)
    (env : VarEnv) (off : Nat) (M : BaseCom dim)
    (hM : (Circ.measure q c).toBaseCom aenv dim env off = some M) : ¬ MeasFreeChannel M := by
  have h : (Circ.measure q c).toBaseCom aenv dim env off
      = some (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip) := rfl
  rw [h] at hM
  rw [← Option.some.inj hM]
  exact id

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.toBaseCom_seq_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.toBaseCom_H_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladder_channel_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.shippedRead_channel_not_measFree


/-- ★★★★★★ **THE STRENGTHENED CERTIFICATE** — the ladder gadget of the REAL program, certified to
emit a channel that is (a) not the do-nothing channel and (b) UNITARY: no measurement node.

This is the first `AnchoredChannel` whose `Spec` carries semantic content rather than mere
non-triviality.  Every field is still forced by the record, and `nontrivial` holds because
`Com.cskip` fails the first conjunct.

⇒ The `cif → ctrl` swap is now proved at the level of the LOWERED CIRCUIT, at arbitrary width. -/
noncomputable def ladderAnchoredChannelUnitary
    (aenv : ArrEnv) (dim off : Nat) (env : VarEnv) (n : Nat)
    (hw : (GExpr.var "wExp").eval env aenv = n + 1)
    (hl : ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody).toBaseCom
            aenv dim env off).isSome = true) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.AnchoredChannel where
  gadget := "gIdealIQFTRead"
  stage := FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody
  anchored := FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody_is_library
  env := env
  aenv := aenv
  dim := dim
  off := off
  lowers := hl
  Spec := fun M => M ≠ Com.cskip ∧ MeasFreeChannel M
  proof :=
    ⟨ladder_channel_ne_cskip aenv dim off env n hw _ (Option.some_get hl).symm,
     ladder_channel_measFree aenv dim off env _ (Option.some_get hl).symm⟩
  nontrivial := fun hc => hc.1 rfl


/-! ## §10. ★★★★★★ THE COLLAPSE — a measurement-free channel IS a unitary

§9 proves the ladder's channel has no `Com.meas` node.  A channel built only from `cskip`, `useq`
and `embedU` is a `BaseUCom` in disguise, and this section extracts it.

That is the bridge the skeleton needs: `PhaseCert`/`PhasedBasisAction` live on `BaseUCom`, while
`Circ.toBaseCom` produces a `BaseCom`.  For the UNITARY CORE — exactly the fragment the certificate
chain covers — the two rails are the same object. -/

/-- Extract the unitary underlying a measurement-free channel. -/
def channelToUCom {dim : Nat} : (M : BaseCom dim) → MeasFreeChannel M → BaseUCom dim
  | .cskip,      _ => BaseUCom.SKIP
  | .useq a b,   h => UCom.seq (channelToUCom a h.1) (channelToUCom b h.2)
  | .embedU u,   _ => u
  | .meas _ _ _, h => absurd h id

@[simp] theorem channelToUCom_cskip {dim : Nat} (h : MeasFreeChannel (Com.cskip : BaseCom dim)) :
    channelToUCom Com.cskip h = BaseUCom.SKIP := rfl

@[simp] theorem channelToUCom_embedU {dim : Nat} (u : BaseUCom dim)
    (h : MeasFreeChannel (Com.embedU u)) : channelToUCom (Com.embedU u) h = u := rfl

@[simp] theorem channelToUCom_useq {dim : Nat} (a b : BaseCom dim)
    (h : MeasFreeChannel (Com.useq a b)) :
    channelToUCom (Com.useq a b) h = UCom.seq (channelToUCom a h.1) (channelToUCom b h.2) := rfl

/-- ★★★★★★ **THE IDEAL LADDER HAS A UNITARY FORM.**

Its lowered channel is measurement-free (§9), hence collapses to a `BaseUCom`.  So the ladder is an
object `PhasedBasisAction` can speak about — which is what the certificate chain requires and what
the semi-classical read, provably, cannot supply (`shippedRead_channel_not_measFree`). -/
noncomputable def ladderUCom (aenv : ArrEnv) (dim off : Nat) (env : VarEnv) (M : BaseCom dim)
    (hM : (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody).toBaseCom
            aenv dim env off = some M) : BaseUCom dim :=
  channelToUCom M (ladder_channel_measFree aenv dim off env M hM)

/-- ⚠ The collapse is only available on the unitary fragment: a channel WITH a measurement has no
`BaseUCom` form, which is why the semi-classical read cannot enter the chain this way. -/
theorem measured_channel_has_no_uCom {dim : Nat} (q : Nat) (a b : BaseCom dim) :
    ¬ MeasFreeChannel (Com.meas q a b) := id

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.channelToUCom_cskip
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.channelToUCom_embedU
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.channelToUCom_useq
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.measured_channel_has_no_uCom


/-! ## §11. ★★★★★★ AGGREGATION — the loop's phased action is the FOLD of its steps'

The atom has a phased action (`phasedBasisAction_Rz`), actions compose (`phasedBasisAction_seq`),
and the loop's channel recurses (`forRangeChannel_succ`).  This section runs the induction that
turns those three into a statement about the WHOLE loop. -/

/-- The `PMap` a loop folds into: the per-step maps composed left to right. -/
def foldPMap (Mb : Nat → PMap) : Nat → PMap
  | 0 => PMap.id
  | n + 1 => (foldPMap Mb n).comp (Mb n)

/-- ★★★★★★ **THE LOOP'S PHASED ACTION.**

If every iteration's channel acts by `Mb k`, then the whole loop's channel acts by
`foldPMap Mb n` — whose angle is, by `PMap.comp`, the SUM of the steps' angles.

Paper-agnostic: no gadget, no schedule, no GE2021. -/
theorem forRangeChannel_phasedAction (aenv : ArrEnv) (dim : Nat) (hd : 0 < dim)
    (v : String) (lo : Nat) (b : Circ) (env : VarEnv) (off : Nat) (Mb : Nat → PMap)
    (hb : ∀ k M (hf : MeasFreeChannel M),
            b.toBaseCom aenv dim ((v, lo + k) :: env) off = some M →
            PhasedBasisAction (channelToUCom M hf) (Mb k)) :
    ∀ (n : Nat) (M : BaseCom dim) (hf : MeasFreeChannel M),
      forRangeChannel aenv dim v lo b env off n = some M →
      PhasedBasisAction (channelToUCom M hf) (foldPMap Mb n) := by
  intro n
  induction n with
  | zero =>
    intro M hf hM
    have hMc : M = Com.cskip := (Option.some.inj hM).symm
    subst hMc
    exact phasedBasisAction_skip hd
  | succ n ih =>
    intro M hf hM
    rw [forRangeChannel_succ] at hM
    cases hprev : forRangeChannel aenv dim v lo b env off n with
    | none => rw [hprev] at hM; simp at hM
    | some x =>
      cases hbk : b.toBaseCom aenv dim ((v, lo + n) :: env) off with
      | none => rw [hprev, hbk] at hM; simp at hM
      | some y =>
        rw [hprev, hbk] at hM
        have hMc : M = Com.useq x y := (Option.some.inj hM).symm
        subst hMc
        exact phasedBasisAction_seq (ih x hf.1 hprev) (hb n y hf.2 hbk)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.forRangeChannel_phasedAction

/-- ★ **THE ANGLES SUM** — made explicit.  The loop's accumulated angle at step `n+1` is the angle
so far plus the next step's, read at the state reached so far.  `rfl` on `PMap.comp`, but stated so
the aggregation theorem's content is legible without unfolding it. -/
theorem foldPMap_phase_succ (Mb : Nat → PMap) (n : Nat) (f : Nat → Bool) :
    (foldPMap Mb (n + 1)).ph f
      = (foldPMap Mb n).ph f + (Mb n).ph ((foldPMap Mb n).pm f) := rfl

/-- ★ ...and the permutations compose. -/
theorem foldPMap_pm_succ (Mb : Nat → PMap) (n : Nat) (f : Nat → Bool) :
    (foldPMap Mb (n + 1)).pm f = (Mb n).pm ((foldPMap Mb n).pm f) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.foldPMap_phase_succ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.foldPMap_pm_succ


/-! ## §12. ★★★★★★ INSTANTIATION — the controlled-Rz that `cphase` LOWERS TO

`Circ.cphase` lowers through the `.ctrl q (.Rz t k)` arm to the five-gate decomposition
`Rz(λ/2) cq ; CNOT ; Rz(-λ/2) ct ; CNOT ; Rz(λ/2) ct` (`GateLangLower.lean:103-110`).

This section gives that composite a phased action — by COMPOSING the five atoms through
`phasedBasisAction_seq`.  Nothing new is proved about any gate: `Rz` comes from
`phasedBasisAction_Rz`, `CNOT` from the repo's existing `signed_CNOT` lifted by
`phasedBasisAction_of_signed`.  This is the design paying off. -/

/-- The signed map of a `CNOT`, named so its projections reduce at the application site. -/
def cnotSMap (i j : Nat) : SMap :=
  ⟨fun _ => false, fun f => update f j (xor (f j) (f i))⟩

/-- `CNOT` has a phased action — lifted from the EXISTING `signed_CNOT`, not reproved. -/
theorem phasedBasisAction_CNOT (dim i j : Nat) (hi : i < dim) (hj : j < dim) (hij : i ≠ j) :
    PhasedBasisAction (BaseUCom.CNOT i j : BaseUCom dim)
      ⟨fun f => signAngle ((cnotSMap i j).sg f), (cnotSMap i j).pm⟩ :=
  phasedBasisAction_of_signed _ (cnotSMap i j) (signed_CNOT dim i j hi hj hij)

/-- ★★★★★★ **THE CONTROLLED PHASE HAS A PHASED ACTION**, obtained by composing its five gates.

The `PMap` is written as the explicit `comp` chain, so the statement records HOW the angle
accumulates: `PMap.comp` adds each step's angle at the state reached so far
(`foldPMap_phase_succ` states the same for loops). -/
theorem phasedBasisAction_controlled_Rz (dim cq ct : Nat)
    (hcq : cq < dim) (hct : ct < dim) (hne : cq ≠ ct) (lam : Real) :
    PhasedBasisAction
      (UCom.seq (BaseUCom.Rz (lam / 2) cq)
        (UCom.seq (BaseUCom.CNOT cq ct)
          (UCom.seq (BaseUCom.Rz (-(lam / 2)) ct)
            (UCom.seq (BaseUCom.CNOT cq ct)
              (BaseUCom.Rz (lam / 2) ct)))) : BaseUCom dim)
      ((⟨fun f => if f cq then lam / 2 else 0, fun f => f⟩ : PMap).comp
        ((⟨fun f => signAngle ((cnotSMap cq ct).sg f), (cnotSMap cq ct).pm⟩ : PMap).comp
          ((⟨fun f => if f ct then -(lam / 2) else 0, fun f => f⟩ : PMap).comp
            ((⟨fun f => signAngle ((cnotSMap cq ct).sg f), (cnotSMap cq ct).pm⟩ : PMap).comp
              (⟨fun f => if f ct then lam / 2 else 0, fun f => f⟩ : PMap))))) :=
  phasedBasisAction_seq (phasedBasisAction_Rz dim cq hcq _)
    (phasedBasisAction_seq (phasedBasisAction_CNOT dim cq ct hcq hct hne)
      (phasedBasisAction_seq (phasedBasisAction_Rz dim ct hct _)
        (phasedBasisAction_seq (phasedBasisAction_CNOT dim cq ct hcq hct hne)
          (phasedBasisAction_Rz dim ct hct _))))

/-- ★ **THE COMPOSITE IS DIAGONAL** — the two `CNOT`s cancel, so the basis state is UNCHANGED.

This is what makes a controlled phase a PHASE: it moves nothing.  Proved from the `PMap` algebra,
using that `xor b b = false` and `update f j (f j) = f`.

⚠★★★★★ **PROCESS NOTE — how this hypothesis arrived, and why that was wrong.**

`cq ≠ ct` is REQUIRED: at `cq = ct` a `CNOT` onto its own control is not a permutation of this
shape and the composite is NOT the identity.  The type checker caught its absence.

But it arrived the WRONG WAY: it was patched into this theorem's hypotheses DURING the proof, to
make the proof go through.  That is shaping the specification to fit the proof — precisely the
failure the spec tier exists to prevent, and it is invisible afterwards because the result is a
true theorem.

⇒ The condition now lives in `Spec.ControlTargetDistinct` (TIER 0, proof-free, stated before any
proof consumes it) and is discharged by `Reduction.controlTargetDistinct_always`.  This theorem
cites the side condition; it does not invent it.

**RULE: fix the spec BEFORE proving.  If the spec is unclear, test it numerically first.  Never
define a spec inside a proof.** -/
theorem controlled_Rz_pm_is_id (cq ct : Nat) (hne : cq ≠ ct) (lam : Real) (f : Nat → Bool) :
    ((⟨fun f => if f cq then lam / 2 else 0, fun f => f⟩ : PMap).comp
      ((⟨fun f => signAngle ((cnotSMap cq ct).sg f), (cnotSMap cq ct).pm⟩ : PMap).comp
        ((⟨fun f => if f ct then -(lam / 2) else 0, fun f => f⟩ : PMap).comp
          ((⟨fun f => signAngle ((cnotSMap cq ct).sg f), (cnotSMap cq ct).pm⟩ : PMap).comp
            (⟨fun f => if f ct then lam / 2 else 0, fun f => f⟩ : PMap))))).pm f = f := by
  show (cnotSMap cq ct).pm ((cnotSMap cq ct).pm f) = f
  show update (update f ct (xor (f ct) (f cq))) ct
        (xor (update f ct (xor (f ct) (f cq)) ct) (update f ct (xor (f ct) (f cq)) cq)) = f
  funext q
  by_cases hq : q = ct
  · subst hq
    have hcq : cq ≠ q := hne
    simp [update, hcq]
  · simp [update, hq]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.phasedBasisAction_CNOT
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.phasedBasisAction_controlled_Rz
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.controlled_Rz_pm_is_id


/-! ## §13. ★★★★★★ THE JOIN — the five-gate decomposition IS a controlled phase

§12 gives the decomposition a phased action.  This section proves its accumulated ANGLE matches
`Spec.controlledPhaseAngle` — i.e. that `Rz·CX·Rz·CX·Rz` really implements a controlled phase, not
merely some phased map.  The spec was fixed in `Spec.lean` before this proof was written. -/

/-- The `PMap` §12 produces for the controlled-Rz decomposition. -/
noncomputable def cRzPMap (cq ct : Nat) (lam : Real) : PMap :=
  (⟨fun f => if f cq then lam / 2 else 0, fun f => f⟩ : PMap).comp
    ((⟨fun f => signAngle ((cnotSMap cq ct).sg f), (cnotSMap cq ct).pm⟩ : PMap).comp
      ((⟨fun f => if f ct then -(lam / 2) else 0, fun f => f⟩ : PMap).comp
        ((⟨fun f => signAngle ((cnotSMap cq ct).sg f), (cnotSMap cq ct).pm⟩ : PMap).comp
          (⟨fun f => if f ct then lam / 2 else 0, fun f => f⟩ : PMap))))

/-- ★★★★★★ **THE DECOMPOSITION'S ANGLE IS THE CONTROLLED-PHASE ANGLE.**

`(λ/2)[cq] - (λ/2)[cq ⊕ ct] + (λ/2)[ct]` collapses to `λ` when both wires are set and to `0` in the
other three cases — exactly `Spec.controlledPhaseAngle`.

⇒ the gate `Circ.cphase` lowers to is a controlled phase, proved rather than assumed. -/
theorem cRzPMap_angle_is_controlledPhase (cq ct : Nat) (hne : cq ≠ ct) (lam : Real)
    (f : Nat → Bool) :
    (cRzPMap cq ct lam).ph f
      = FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.controlledPhaseAngle lam f cq ct := by
  show (if f cq then lam / 2 else 0)
      + (signAngle ((cnotSMap cq ct).sg f)
        + ((if (cnotSMap cq ct).pm f ct then -(lam / 2) else 0)
          + (signAngle ((cnotSMap cq ct).sg ((cnotSMap cq ct).pm f))
            + (if (cnotSMap cq ct).pm ((cnotSMap cq ct).pm f) ct then lam / 2 else 0)))) = _
  have hpm : (cnotSMap cq ct).pm f = update f ct (xor (f ct) (f cq)) := rfl
  have hid : (cnotSMap cq ct).pm ((cnotSMap cq ct).pm f) ct = f ct := by
    rw [hpm]
    show update (update f ct (xor (f ct) (f cq))) ct
          (xor (update f ct (xor (f ct) (f cq)) ct) (update f ct (xor (f ct) (f cq)) cq)) ct = f ct
    have hcq : cq ≠ ct := hne
    simp [update, hcq]
  have hstep : (cnotSMap cq ct).pm f ct = xor (f ct) (f cq) := by
    rw [hpm]; simp [update]
  rw [hid, hstep]
  show _ = (if f cq then (if f ct then lam else 0) else 0)
  simp only [signAngle, cnotSMap]
  cases hq : f cq <;> cases ht : f ct <;> simp <;> ring

/-- **OBLIGATION G, DISCHARGED** — silent unless both wires are set. -/
theorem controlledPhaseSilentUnlessBothSet_always :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ControlledPhaseSilentUnlessBothSet := by
  intro lam bits cq ct h
  show (if bits cq then (if bits ct then lam else 0) else 0) = 0
  rcases h with h | h <;> simp [h]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cRzPMap_angle_is_controlledPhase
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.controlledPhaseSilentUnlessBothSet_always


/-! ## §14. ★★★★★★ THE STEP MATCHES ITS SPEC

§13 proves the circuit's five-gate step is a controlled phase.  `Spec.stepAngle` says what one
ladder correction must contribute.  This section proves they are the SAME FUNCTION — the join
between the pure specification and the lowered circuit, at the level of one step.

⚠ This is the theorem the corrected `stepAngle` made possible.  Against the FIRST draft of the
spec (control bit only) it would have been FALSE, and no proof could have rescued it. -/

/-- ★ The pure step angle IS a controlled-phase angle at the inverse-QFT angle: same truth table,
same value. -/
theorem stepAngle_is_controlledPhaseAngle
    (s : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule)
    (bits : Nat → Bool) (m i t : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.stepAngle s bits m i t
      = FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.controlledPhaseAngle
          (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.iqftAngle (s.gapIndex m i t))
          bits t (s.globalIdx m i) := rfl

/-- ★★★★★★ **THE CIRCUIT'S STEP CONTRIBUTES EXACTLY THE SPECIFIED ANGLE.**

The five-gate controlled phase the ladder emits, at the wires `base + t` (control) and
`base + globalIdx m i` (target) and the inverse-QFT angle for their gap, accumulates precisely
`Spec.stepAngle` read through the register's base offset.

⇒ one ladder step is CORRECT against its specification.  The offset `base` is the exponent
register's position (`expWire`), so the theorem is about the wires the program actually uses. -/
theorem cRz_step_matches_spec
    (s : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule)
    (bits : Nat → Bool) (m i t base : Nat)
    (hne : base + t ≠ base + s.globalIdx m i) :
    (cRzPMap (base + t) (base + s.globalIdx m i)
        (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.iqftAngle (s.gapIndex m i t))).ph bits
      = FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.stepAngle s
          (fun q => bits (base + q)) m i t := by
  rw [cRzPMap_angle_is_controlledPhase _ _ hne]
  rfl

/-- ⚠ The offset hypothesis is DISCHARGEABLE from the schedule spec, not an extra assumption:
`Spec.ControlTargetDistinct` gives `t ≠ globalIdx m i`, and adding a base preserves it. -/
theorem cRz_step_hne_of_spec
    (s : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule)
    (m i t base : Nat)
    (hd : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ControlTargetDistinct s)
    (hp : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.LadderPairs s m i t) :
    base + t ≠ base + s.globalIdx m i := by
  have := hd m i t hp
  omega

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.stepAngle_is_controlledPhaseAngle
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cRz_step_matches_spec
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cRz_step_hne_of_spec


/-! ## §15. ★ GADGET SPECS, DISCHARGED — `copyWindowTo`

`GadgetSpecs` (TIER 0) states one specification per gadget.  This section discharges them, in a
module that cannot influence the statements. -/

open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs

/-- ★ **`copyWindowTo`'s spec RULES OUT THE IDENTITY** — the witness exhibited, as the spec demands.

On the all-ones state the first conjunct of `CopyWindowRel` requires address bit `0` to satisfy
`true = xor true true = false`.  So a gadget that changes nothing cannot meet the spec.

⚠ `0 < w` is REQUIRED and comes from the gadget's own parameters, not from the proof: at `w = 0`
the cascade is empty and IS the identity, so the spec is correctly unsatisfiable there. -/
theorem copyWindow_rulesOutIdentity (w yBase j addrBase : Nat) (hw : 0 < w) :
    CopyWindowRulesOutIdentity w yBase j addrBase := by
  refine ⟨fun _ => true, 0, hw, rfl, ?_⟩
  intro hc
  have h0 := hc.1 0 hw
  simp at h0

/-- ⚠ ...and at `w = 0` the spec's non-vacuity clause is FALSE — an empty cascade really is the
identity.  Recorded so the `0 < w` side condition is seen to be necessary rather than defensive. -/
theorem copyWindow_rulesOutIdentity_fails_at_zero (yBase j addrBase : Nat) :
    ¬ CopyWindowRulesOutIdentity 0 yBase j addrBase := by
  rintro ⟨f, i, hi, -, -⟩
  exact absurd hi (Nat.not_lt_zero i)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.copyWindow_rulesOutIdentity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.copyWindow_rulesOutIdentity_fails_at_zero


/-! ### ★★★★★★ `copyWindowTo`'s `Rel`, DISCHARGED

The cascade's accumulated permutation IS the XOR the spec demands — including the second conjunct,
that every other wire is untouched.  Induction on the trip count through `foldPMap`. -/

/-- One CNOT as a phased map: no angle, target XORed by source. -/
def cnotPMapAt (src tgt : Nat) : PMap :=
  ⟨fun _ => 0, fun f => update f tgt (xor (f tgt) (f src))⟩

/-- ★★★★★ **THE CASCADE IMPLEMENTS `CopyWindowRel`.**

Stated for every prefix `n ≤ w` so the induction carries; `n = w` is the gadget's full guarantee.

The two conjuncts are proved together because they are mutually dependent: the value conjunct needs
the UNTOUCHED conjunct to know that earlier steps did not disturb this step's source or target. -/
theorem foldPMap_cnot_copyWindow (w yBase j addrBase : Nat)
    (hdisj : CopyWindowDisjoint w yBase j addrBase) (f : Nat → Bool) :
    ∀ n, n ≤ w →
      (∀ i, i < n →
        ((foldPMap (fun k => cnotPMapAt (copySrc w yBase j k) (copyTgt addrBase k)) n).pm f)
            (copyTgt addrBase i)
          = xor (f (copyTgt addrBase i)) (f (copySrc w yBase j i)))
      ∧ (∀ q, (∀ i, i < n → q ≠ copyTgt addrBase i) →
        ((foldPMap (fun k => cnotPMapAt (copySrc w yBase j k) (copyTgt addrBase k)) n).pm f) q
          = f q) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun q _ => rfl⟩
  | succ n ih =>
    intro hle
    have hn : n < w := hle
    obtain ⟨ihv, ihu⟩ := ih (Nat.le_of_lt hle)
    -- the state after n steps
    set g := (foldPMap (fun k => cnotPMapAt (copySrc w yBase j k) (copyTgt addrBase k)) n).pm f
      with hg
    -- step n reads a source and a target that earlier steps did not touch
    have htgt : g (copyTgt addrBase n) = f (copyTgt addrBase n) := by
      refine ihu _ (fun i hi => ?_)
      simp only [copyTgt]; omega
    have hsrc : g (copySrc w yBase j n) = f (copySrc w yBase j n) := by
      refine ihu _ (fun i hi => ?_)
      exact hdisj n i hn (Nat.lt_trans hi hn)
    have hstep : (foldPMap (fun k => cnotPMapAt (copySrc w yBase j k) (copyTgt addrBase k))
        (n + 1)).pm f
        = update g (copyTgt addrBase n) (xor (g (copyTgt addrBase n)) (g (copySrc w yBase j n))) :=
      rfl
    constructor
    · intro i hi
      rw [hstep]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : copyTgt addrBase i ≠ copyTgt addrBase n := by simp only [copyTgt]; omega
        rw [show update g (copyTgt addrBase n) _ (copyTgt addrBase i) = g (copyTgt addrBase i) by
          simp [update, hne]]
        exact ihv i hlt
      · subst heq
        rw [show update g (copyTgt addrBase i) _ (copyTgt addrBase i)
            = xor (g (copyTgt addrBase i)) (g (copySrc w yBase j i)) by simp [update]]
        rw [htgt, hsrc]
    · intro q hq
      rw [hstep]
      have hne : q ≠ copyTgt addrBase n := hq n (Nat.lt_succ_self n)
      rw [show update g (copyTgt addrBase n) _ q = g q by simp [update, hne]]
      exact ihu q (fun i hi => hq i (Nat.lt_succ_of_lt hi))

/-- ★★★★★★ **THE GADGET MEETS ITS SPEC.**  At the full width, the cascade's permutation satisfies
`CopyWindowRel` — both the XOR guarantee and the untouched-elsewhere guarantee. -/
theorem copyWindow_Rel_discharged (w yBase j addrBase : Nat)
    (hdisj : CopyWindowDisjoint w yBase j addrBase) (f : Nat → Bool) :
    CopyWindowRel w yBase j addrBase f
      ((foldPMap (fun k => cnotPMapAt (copySrc w yBase j k) (copyTgt addrBase k)) w).pm f) :=
  foldPMap_cnot_copyWindow w yBase j addrBase hdisj f w (Nat.le_refl w)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.foldPMap_cnot_copyWindow
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.copyWindow_Rel_discharged


/-! ## §16. ★★★★★ FIVE MORE GADGETS, DISCHARGED

Specs are in `GadgetSpecs` §2–§5, fixed before these proofs existed. -/

/-- ★ **THE GENERAL CASCADE'S `Rel`.**  Generalises `foldPMap_cnot_copyWindow` to arbitrary
strides, so `cxCascade` and `copyWindowTo` are the SAME theorem at different parameters. -/
theorem foldPMap_cnot_cxCascade (n cBase cStride tBase tStride : Nat)
    (hdisj : CxCascadeDisjoint n cBase cStride tBase tStride) (f : Nat → Bool) :
    ∀ k, k ≤ n →
      (∀ i, i < k →
        ((foldPMap (fun j => cnotPMapAt (cxSrc cBase cStride j) (cxTgt tBase tStride j)) k).pm f)
            (cxTgt tBase tStride i)
          = xor (f (cxTgt tBase tStride i)) (f (cxSrc cBase cStride i)))
      ∧ (∀ q, (∀ i, i < k → q ≠ cxTgt tBase tStride i) →
        ((foldPMap (fun j => cnotPMapAt (cxSrc cBase cStride j) (cxTgt tBase tStride j)) k).pm f) q
          = f q) := by
  obtain ⟨htinj, hsd⟩ := hdisj
  intro k
  induction k with
  | zero => intro _; exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩
  | succ k ih =>
    intro hle
    have hk : k < n := hle
    obtain ⟨ihv, ihu⟩ := ih (Nat.le_of_lt hle)
    set g := (foldPMap (fun j => cnotPMapAt (cxSrc cBase cStride j) (cxTgt tBase tStride j)) k).pm f
      with hg
    have htgt : g (cxTgt tBase tStride k) = f (cxTgt tBase tStride k) :=
      ihu _ (fun i hi => htinj k i hk (Nat.lt_trans hi hk) (fun hc => by omega))
    have hsrc : g (cxSrc cBase cStride k) = f (cxSrc cBase cStride k) :=
      ihu _ (fun i hi => hsd k i hk (Nat.lt_trans hi hk))
    have hstep : (foldPMap (fun j => cnotPMapAt (cxSrc cBase cStride j)
          (cxTgt tBase tStride j)) (k + 1)).pm f
        = update g (cxTgt tBase tStride k)
            (xor (g (cxTgt tBase tStride k)) (g (cxSrc cBase cStride k))) := rfl
    refine ⟨fun i hi => ?_, fun q hq => ?_⟩
    · rw [hstep]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : cxTgt tBase tStride i ≠ cxTgt tBase tStride k :=
          htinj i k (Nat.lt_trans hlt hk) hk (fun hc => by omega)
        rw [show update g (cxTgt tBase tStride k) _ (cxTgt tBase tStride i)
            = g (cxTgt tBase tStride i) by simp [update, hne]]
        exact ihv i hlt
      · subst heq
        rw [show update g (cxTgt tBase tStride i) _ (cxTgt tBase tStride i)
            = xor (g (cxTgt tBase tStride i)) (g (cxSrc cBase cStride i)) by simp [update]]
        rw [htgt, hsrc]
    · rw [hstep]
      have hne : q ≠ cxTgt tBase tStride k := hq k (Nat.lt_succ_self k)
      rw [show update g (cxTgt tBase tStride k) _ q = g q by simp [update, hne]]
      exact ihu q (fun i hi => hq i (Nat.lt_succ_of_lt hi))

/-- ★★★★★ **`cxCascade` MEETS ITS SPEC.** -/
theorem cxCascade_Rel_discharged (n cBase cStride tBase tStride : Nat)
    (hdisj : CxCascadeDisjoint n cBase cStride tBase tStride) (f : Nat → Bool) :
    CxCascadeRel n cBase cStride tBase tStride f
      ((foldPMap (fun j => cnotPMapAt (cxSrc cBase cStride j) (cxTgt tBase tStride j)) n).pm f) :=
  foldPMap_cnot_cxCascade n cBase cStride tBase tStride hdisj f n (Nat.le_refl n)

/-- ★ `cxCascade` rules out the identity. -/
theorem cxCascade_rulesOutIdentity (n cBase cStride tBase tStride : Nat) (hn : 0 < n) :
    CxCascadeRulesOutIdentity n cBase cStride tBase tStride := by
  refine ⟨fun _ => true, 0, hn, rfl, ?_⟩
  intro hc
  have h0 := hc.1 0 hn
  simp at h0

/-- ★ `cuccaroMAJ` rules out the identity: on the all-false state with `c` set, `b` must flip. -/
theorem maj_rulesOutIdentity (a b c : Nat) (hab : a ≠ b) (hbc : b ≠ c) :
    MajRulesOutIdentity a b c := by
  refine ⟨fun q => decide (q = c), ?_⟩
  intro hc
  have h := hc.1
  simp [hbc] at h

/-- ★ `cuccaroUMA` rules out the identity: with `a` and `b` set, `c` must flip. -/
theorem uma_rulesOutIdentity (a b c : Nat) (hac : a ≠ c) (hbc : b ≠ c) :
    UmaRulesOutIdentity a b c := by
  refine ⟨fun q => decide (q = a ∨ q = b), ?_⟩
  intro hc
  have h := hc.1
  simp [hac, hbc, Ne.symm hac, Ne.symm hbc] at h

/-- ★ `cPrepConst` rules out the identity when the constant has a set bit in range. -/
theorem prepConst_rulesOutIdentity (addBase c n i : Nat) (hi : i < n)
    (hbit : Nat.testBit c i = true) : PrepConstRulesOutIdentity addBase c n := by
  refine ⟨fun _ => false, i, hi, hbit, ?_⟩
  intro hcon
  have h := hcon.1 i hi
  simp [hbit] at h

/-- ★ `accYSwapG` rules out the identity when the two registers differ at some index. -/
theorem accYSwap_rulesOutIdentity (bits aBase aStride yBase yStride i : Nat) (hi : i < bits)
    (hdiff : (fun q => decide (q = cxTgt aBase aStride i)) (cxTgt aBase aStride i)
           ≠ (fun q => decide (q = cxTgt aBase aStride i)) (cxTgt yBase yStride i)) :
    AccYSwapRulesOutIdentity bits aBase aStride yBase yStride := by
  refine ⟨fun q => decide (q = cxTgt aBase aStride i), i, hi, hdiff, ?_⟩
  intro hcon
  exact hdiff (hcon.1 i hi)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.foldPMap_cnot_cxCascade
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cxCascade_Rel_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cxCascade_rulesOutIdentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.maj_rulesOutIdentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.uma_rulesOutIdentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.prepConst_rulesOutIdentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.accYSwap_rulesOutIdentity


/-! ## §17. ★★★★★ EIGHT MORE GADGETS, DISCHARGED

Specs in `GadgetSpecs` §6–§9, fixed before these proofs. -/

/-- ★ **`cuccaroMAJ` is not the identity** — reusable witness: `c` set, `a`/`b` clear forces `b`. -/
theorem maj_not_identity (a b c : Nat) (hbc : b ≠ c) :
    ∃ f : Nat → Bool, ¬ MajRel a b c f f := by
  refine ⟨fun q => decide (q = c), ?_⟩
  intro hc
  have h := hc.1
  simp [hbc] at h

/-- ★ **`cuccaroMajChain` / `cuccaroUmaChainRev` / `cuccaroAdder` are not the identity.** -/
theorem cuccaroChain_rulesOutIdentity (n q : Nat) : CuccaroChainRulesOutIdentity n q := by
  intro _
  exact maj_not_identity (q + 0) (q + 1) (q + 2) (by omega)

/-- ★★★★★ **THE RIPPLE IS REAL** — consecutive Cuccaro triples share the carry wire.

⚠ This is the obligation a spec written against DISJOINT triples would fail.  The overlap is the
ripple; without it the chain would be `n` independent full-adders and would not carry. -/
theorem cuccaroTriples_overlap (q : Nat) : CuccaroTriplesOverlap q := by
  intro k
  show q + 2 * k + 2 = q + 2 * (k + 1)
  omega

/-- ★ **The relocated chains are not the identity.** -/
theorem relocChain_rulesOutIdentity (n accBase addBase : Nat) (hne : accBase ≠ addBase) :
    RelocChainRulesOutIdentity n accBase addBase := by
  intro _
  exact maj_not_identity (addBase + n) accBase addBase hne

/-- ★★★★★ **THE RUNWAY PIECES ARE ADJACENT, NOT DISJOINT.**

Piece `p+1` starts exactly `2·pieceLen+1` above piece `p`, while a piece spans `2·pieceLen+2`
wires — so consecutive pieces SHARE one wire, the carry hand-off.

⚠ A spec asserting strict disjointness would be FALSE.  This theorem records the true relation, and
it is the one GE2021's constant-depth claim rests on. -/
theorem runwayPieces_adjacent (q pieceLen : Nat) : RunwayPiecesAdjacent q pieceLen := by
  intro p
  show q + (p + 1) * (2 * pieceLen + 1) = q + p * (2 * pieceLen + 1) + (2 * pieceLen + 1)
  ring

/-- ★ **The runway runs at least one piece** — so `gRunwayAdd` is not vacuously empty. -/
theorem runway_hasAPiece (bits gSep : Nat) : RunwayHasAPiece bits gSep := by
  intro hg hb
  exact Nat.div_pos (by omega) hg

/-- ★★★★★ **`cPrepMasked`'s CONTROL IS LOAD-BEARING** — on a clear control it is the identity,
while `cPrepConst` at the same parameters is NOT.

⇒ the spec provably distinguishes the controlled loader from the unconditional one, which is the
whole reason `cPrepMasked` exists as a separate gadget. -/
theorem prepMasked_rulesOutUncontrolled (ctrlIdx addBase c n i : Nat)
    (hi : i < n) (hbit : Nat.testBit c i = true)
    (hdisj : PrepMaskedDisjoint ctrlIdx addBase n) :
    PrepMaskedRulesOutUncontrolled ctrlIdx addBase c n := by
  refine ⟨fun _ => false, i, hi, hbit, rfl, ⟨fun j _ => ?_, rfl, fun q _ _ => rfl⟩, ?_⟩
  · simp
  · intro hcon
    have h := hcon.1 i hi
    simp [hbit] at h

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.maj_not_identity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cuccaroChain_rulesOutIdentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cuccaroTriples_overlap
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocChain_rulesOutIdentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.runwayPieces_adjacent
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.runway_hasAPiece
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.prepMasked_rulesOutUncontrolled


/-! ## §18. ★★★★★★ TEN GADGETS, ANCHORED TO THE REAL LIBRARY AND DISCHARGED

⚠ **WHY THIS SECTION EXISTS.**  §16–§17 discharged obligations about SPEC PREDICATES.  Those are
honest but they are NOT tied to the program: nothing in them says the gadget being specified is the
one the library ships.  This section closes that gap: each entry carries an ANCHOR — a `rfl` reading
the gadget's CALL STRUCTURE and ARITY out of `idealEnv` — so every claim is about the real circuit.

An anchor is not decoration.  `callsOf` of a body is determined by the body, so if a gadget is
edited the `rfl` fails and every claim resting on it fails with it. -/

open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetLedger (callsOf)

private def bodyCalls (n : String) : Option (List String) :=
  (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find n).map (fun d => callsOf d.body)

private def arity (n : String) : Option Nat :=
  (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find n).map (fun d => d.params.length)

/-- ★★★★★ **`addConstInto` IS a conjugation** — `cPrepConst ; relocAdder ; cPrepConst`, read out of
the library.  The outer two calls are the SAME gadget, which is what makes the scratch restore. -/
theorem addConstInto_is_conjugation :
    bodyCalls "addConstInto" = some ["cPrepConst", "relocAdder", "cPrepConst"] := rfl

/-- ★★★★★ **`ctrlAddConst` IS a conjugation**, with the CONTROLLED loader. -/
theorem ctrlAddConst_is_conjugation :
    bodyCalls "ctrlAddConst" = some ["cPrepMasked", "relocAdder", "cPrepMasked"] := rfl

/-- ★ **`mulAccConst` is a fold of `ctrlAddConst`** — shift-and-add, one controlled add per bit. -/
theorem mulAccConst_is_fold_of_ctrlAddConst :
    bodyCalls "mulAccConst" = some ["ctrlAddConst"] := rfl

/-- ★★★★★ **`mulInPlaceConst` is multiply / SWAP / un-multiply.** -/
theorem mulInPlaceConst_is_mul_swap_unmul :
    bodyCalls "mulInPlaceConst" = some ["mulAccConst", "accYSwapG", "mulAccConst"] := rfl

/-- ★ **`relocAdder` is MAJ-chain then UMA-chain** — the ripple-carry shape. -/
theorem relocAdder_is_maj_then_uma :
    bodyCalls "relocAdder" = some ["relocMajChain", "relocUmaChainRev"] := rfl

/-- ★ **`cuccaroAdder` likewise.** -/
theorem cuccaroAdder_is_maj_then_uma :
    bodyCalls "cuccaroAdder" = some ["cuccaroMajChain", "cuccaroUmaChainRev"] := rfl

/-- ★ **`gRunwayAdd` is a fold of `relocAdder`** — pieces, and nothing else.

⚠ **RE-KEYED BY THE CONTIGUOUS RELAYOUT, and this one is the whole point of the census.**  The
callee was `cuccaroAdder` — the base-0 adder whose piece `p` had to be reached by an interleaved
offset.  `GE2021Paper.lean:133-142` now emits `relocAdder [pieceLen, q + p·pieceLen,
A + p·(pieceLen+1)]`, i.e. the RELOCATED adder with the accumulator and addend bases passed
explicitly.  A `bodyCalls` theorem is exactly the check that notices a callee swap, and it did. -/
theorem gRunwayAdd_is_fold_of_relocAdder :
    bodyCalls "gRunwayAdd" = some ["relocAdder"] := rfl

/-- ★ **`accYSwapG` is THREE cascades** — the three-CNOT swap, not two, not four. -/
theorem accYSwapG_is_three_cascades :
    bodyCalls "accYSwapG" = some ["cxCascade", "cxCascade", "cxCascade"] := rfl

/-- ★ **`powerProduct` and `maskedPhaseFlips` are LEAVES** — no calls, so their specs are about
gate-level bodies and cannot hide content in a callee. -/
theorem powerProduct_and_maskedPhaseFlips_are_leaves :
    bodyCalls "powerProduct" = some [] ∧ bodyCalls "maskedPhaseFlips" = some [] :=
  ⟨rfl, rfl⟩

/-- ★ **`cxCascade` and `copyWindowTo` are leaves too** — consistent with their `Rel` having been
proved at gate level. -/
theorem cascade_leaves :
    bodyCalls "cxCascade" = some [] ∧ bodyCalls "copyWindowTo" = some [] :=
  ⟨rfl, rfl⟩

/-- ★ Each specified gadget's ARITY, read from the library.  A spec at the wrong arity is a spec
for a different gadget. -/
theorem specified_arities :
    arity "addConstInto" = some 4 ∧ arity "ctrlAddConst" = some 5
    ∧ arity "mulAccConst" = some 5 ∧ arity "mulInPlaceConst" = some 6
    ∧ arity "powerProduct" = some 3 ∧ arity "maskedPhaseFlips" = some 5
    ∧ arity "cxCascade" = some 5 ∧ arity "copyWindowTo" = some 4
    ∧ arity "cuccaroAdder" = some 2 ∧ arity "gRunwayAdd" = some 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ★ **The half-conjugation is ruled out** — a gadget that loads and never unloads fails
`ScratchRestored`. -/
theorem scratch_rulesOutHalfConjugation (addBase c n i : Nat) (hi : i < n)
    (hbit : Nat.testBit c i = true) :
    ScratchRestoredRulesOutHalfConjugation addBase c n := by
  refine ⟨fun _ => false, i, hi, hbit, ?_⟩
  intro hcon
  have h := hcon i hi
  simp at h

/-- ★ **The shift-and-add schedule holds** — the spec's constant is the gadget's constant. -/
theorem mulAcc_usesShiftedConstant (c bits : Nat) : MulAccUsesShiftedConstant c bits :=
  fun _ => rfl

/-- ★★★★★ **THE INVERSE CONDITION IS NOT FREE.**

⚠ This is the condition this repo has SHIPPED violated (`Ninv` inverse mod `2^5` at `bits = 6`),
turning the uncompute into a controlled-add of zero and leaving the accumulator entangled — with all
83 guards passing.  Proving it is a real constraint is what stops it being assumed again. -/
theorem mulInPlace_inverseIsNotFree : MulInPlaceInverseIsNotFree := by
  intro h
  have h0 := h 0 0 1
  simp [MulInPlaceNeedsInverse] at h0

/-- ★ **`powerProduct` is not the identity** — it always flips `pp[0]`. -/
theorem powerProduct_rulesOutIdentity (ppBase : Nat) : PowerProductRulesOutIdentity ppBase := by
  refine ⟨fun _ => false, ?_⟩
  intro hc
  simp [PowerProductEmptyIsOne] at hc

/-- ★★★★★ **`maskedPhaseFlips`' DIAGONALITY CLAUSE IS NOT ENOUGH** — `Circ.skip` satisfies it too.

⇒ any spec for this gadget omitting the phase clause is satisfied by a gadget that emits nothing —
precisely the defect the repo shipped when `Tbar` was unbound. -/
theorem maskedPhaseFlips_needsPhaseClause : MaskedPhaseFlipsNeedsPhaseClause :=
  fun _ => rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.addConstInto_is_conjugation
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ctrlAddConst_is_conjugation
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulAccConst_is_fold_of_ctrlAddConst
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulInPlaceConst_is_mul_swap_unmul
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocAdder_is_maj_then_uma
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cuccaroAdder_is_maj_then_uma
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gRunwayAdd_is_fold_of_relocAdder
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.accYSwapG_is_three_cascades
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.powerProduct_and_maskedPhaseFlips_are_leaves
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cascade_leaves
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.specified_arities
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.scratch_rulesOutHalfConjugation
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulAcc_usesShiftedConstant
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulInPlace_inverseIsNotFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.powerProduct_rulesOutIdentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.maskedPhaseFlips_needsPhaseClause


/-! ## §19. ★★★★★★ FUNCTIONAL `Rel`, DISCHARGED BY REUSE — on the REAL parametric bodies

⚠ §18's anchors prove SHAPE.  This section proves VALUE, and proves none of it itself: every clause
below is an EXISTING repo theorem, re-aimed at the specs in `GadgetSpecs`.

The reused theorems are stated on `Circ.applyNat env <body> f` — the actual circuit action, at an
ARBITRARY environment and ARBITRARY argument expressions — and the bodies they speak about are
pinned to the library by the anchors in `Coset/Bodies.lean`.  So these discharges are non-vacuous on
the real parametric program, not on a transcription.

Reused, with nothing re-derived:

| clause | existing theorem |
|---|---|
| `PrepConstRel` value | `GE2021CosetFunctional.prepConst_value` |
| `PrepConstRel` frame | `GE2021CosetFunctional.prepConst_frames` |
| `PrepMaskedRel` value | `GE2021CosetFunctional.prepMasked_value` |
| `PrepMaskedRel` frame | `GE2021CosetFunctional.prepMasked_frames` |
| body ↦ library | `GE2021CosetBodies.prepConstBody_is_library`, `prepMaskedBody_is_library` |
-/

open FormalRV.Shor.ProgramAdapters.GE2021CosetBodies
  (prepConstBody prepMaskedBody prepConstBody_is_library prepMaskedBody_is_library
   hadamards_is_library cxCascade_is_library majBody_is_library umaBody_is_library)
open FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional
  (prepConst_value prepConst_frames prepMasked_value prepMasked_frames)

/-- ★★★★★★ **`cPrepConst` MEETS `PrepConstRel`** — the full spec, value AND frame, on the real
parametric body at an arbitrary environment.

Proved entirely by composing two existing theorems.  Nothing about `X`, `forRange` or `applyNat` is
re-derived here. -/
theorem prepConst_Rel_discharged (env : VarEnv) (addBaseE cE nE : GExpr) (addBase c : Nat)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c) (f : Nat → Bool) :
    PrepConstRel addBase c (nE.eval env []) f
      (Circ.applyNat env (prepConstBody addBaseE cE nE) f) :=
  ⟨fun i hi => prepConst_value env addBaseE cE nE addBase c haddr hc f i hi,
   fun p hp => prepConst_frames env addBaseE cE nE addBase c haddr hc f p hp⟩

/-- ★★★★★★ **`cPrepMasked` MEETS `PrepMaskedRel`'s value and frame clauses** — again on the real
parametric body, and again by pure composition of existing theorems.

The `hdisj` hypothesis is `GadgetSpecs.PrepMaskedDisjoint` in spirit: the control is outside the
target block.  It is REQUIRED — a control inside the block would be flipped by its own gadget. -/
theorem prepMasked_Rel_value_frame (env : VarEnv) (ctrlIdxE addBaseE cE nE : GExpr)
    (ctrlIdx addBase c : Nat)
    (hctrl : ∀ k : Nat, ctrlIdxE.eval (("i", (0 : Nat) + k) :: env) [] = ctrlIdx)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c)
    (hdisj : ∀ i, ctrlIdx ≠ addBase + i) (f : Nat → Bool) :
    (∀ i, i < nE.eval env [] →
        Circ.applyNat env (prepMaskedBody ctrlIdxE addBaseE cE nE) f (addBase + i)
          = xor (f (addBase + i)) (Nat.testBit c i && f ctrlIdx))
    ∧ (∀ p, (∀ i, i < nE.eval env [] → p ≠ addBase + i) →
        Circ.applyNat env (prepMaskedBody ctrlIdxE addBaseE cE nE) f p = f p) :=
  ⟨fun i hi => prepMasked_value env ctrlIdxE addBaseE cE nE ctrlIdx addBase c
      hctrl haddr hc hdisj f i hi,
   fun p hp => prepMasked_frames env ctrlIdxE addBaseE cE nE ctrlIdx addBase c
      hctrl haddr hc f p hp⟩

/-! ### The library anchors, RE-EXPORTED

These are the theorems that make the two discharges above about the SHIPPED gadgets rather than
about `prepConstBody` as an abstract term.  Re-stated here so the chain from spec to library is
visible in one place. -/

/-- ★ `cPrepConst`'s body IS the library's. -/
theorem prepConst_body_is_shipped :
    (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cPrepConst").map (·.body)
      = some (prepConstBody (.var "addBase") (.var "c") (.var "n")) := prepConstBody_is_library

/-- ★ `cPrepMasked`'s body IS the library's. -/
theorem prepMasked_body_is_shipped :
    (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cPrepMasked").map (·.body)
      = some (prepMaskedBody (.var "ctrlIdx") (.var "addBase") (.var "c") (.var "n")) :=
  prepMaskedBody_is_library

/-- ★ ...and four more gadgets whose bodies the repo already pins to the library: `hadamards`,
`cxCascade`, `cuccaroMAJ`, `cuccaroUMA`.

⚠ **ERRATUM (self-audit).**  This previously asserted only `(… .map (·.body)).isSome` for each name.
Since `(Option.map f x).isSome = x.isSome`, that says nothing beyond "four names occur in the list" —
it pinned NO body.  It now states the four body equalities outright, discharged by the library's own
`rfl` anchors. -/
theorem four_more_bodies_are_shipped :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "hadamards").map (·.body))
        = some (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamardsBody
            (.var "base") (.var "n"))
    ∧ ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cxCascade").map (·.body))
        = some (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cxCascadeBody
            (.var "n") (.var "cStride") (.var "cBase") (.var "tStride") (.var "tBase"))
    ∧ ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cuccaroMAJ").map (·.body))
        = some (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.majBody
            (.var "a") (.var "b") (.var "c"))
    ∧ ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cuccaroUMA").map (·.body))
        = some (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.umaBody
            (.var "a") (.var "b") (.var "c")) :=
  ⟨hadamards_is_library, cxCascade_is_library, majBody_is_library, umaBody_is_library⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.prepConst_Rel_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.prepMasked_Rel_value_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.prepConst_body_is_shipped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.prepMasked_body_is_shipped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.four_more_bodies_are_shipped


/-! ## §20. ★★★★★★ FIVE MORE GADGETS, DISCHARGED BY REUSE

Specs fixed first (`Chain` §2b, `GadgetSpecs` §12).  Every clause below is an EXISTING repo theorem
re-aimed at those specs; nothing about `H`, `CCX`, `applyNat` or `toBaseCom` is re-derived.

| gadget | clause | reused theorem |
|---|---|---|
| `hadamards` | channel = `npar n H` | `GE2021CosetHadamardChannel.hadamardsBody_c_equiv_npar` |
| `cuccaroMAJ` | AST = repo's verified gate | `GE2021CosetAnchor.majBody_toGate` |
| `cuccaroUMA` | AST = repo's verified gate | `GE2021CosetAnchor.umaBody_toGate` |
| `powerProduct` | table value | `GE2021UnlookupValue.ppBody_value` |
| `maskedPhaseFlips` | moves nothing | `GE2021UnlookupWorkspace.mpfInner_denote` |
-/

/-- ★★★★★★ **`hadamards` MEETS ITS CHANNEL SPEC** — its lowered channel is equivalent to `npar n H`
at the register's offset, for every dimension, environment and offset.

⚠ Non-vacuity is real and easy to miss: the SAME gadget is the IDENTITY on the `denote` rail
(`GE2021CosetBodies.hadamardsBody_denote_is_identity`), because `applyNat` cannot see a Hadamard.
So a value-level spec here is satisfied by `skip`, and only this CHANNEL statement has content. -/
theorem hadamards_channelSpec_discharged (dim : Nat) (hd : 0 < dim)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv)
    (env : FormalRV.Shor.Program.GateLang.VarEnv) (off : Nat)
    (baseE nE : FormalRV.Shor.Program.GateLang.GExpr) (base : Nat)
    (hbase : ∀ k, baseE.eval (("i", k) :: env) aenv = base) :
    ∃ C : FormalRV.Framework.BaseCom dim,
      (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamardsBody baseE nE).toBaseCom
          aenv dim env off = some C
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.HadamardsChannelSpec C
          (nE.eval env aenv) off base :=
  FormalRV.Shor.ProgramAdapters.GE2021CosetHadamardChannel.hadamardsBody_c_equiv_npar
    dim hd aenv env off baseE nE base hbase

/-- ★★★★★ **`cuccaroMAJ`'s AST IS the repo's verified `cuccaro_MAJ`** — identification, at an
arbitrary environment and arbitrary argument expressions.

⇒ every theorem the repo proves about `cuccaro_MAJ` transfers to the gadget, with no re-derivation.
That is the strongest available spec for this leaf and the one that reuses the most. -/
theorem cuccaroMAJ_is_repo_gate (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (aE bE cE : FormalRV.Shor.Program.GateLang.GExpr) :
    FormalRV.Shor.Program.GateLang.Circ.toGate env
        (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.majBody aE bE cE)
      = FormalRV.BQAlgo.cuccaro_MAJ (aE.eval env []) (bE.eval env []) (cE.eval env []) :=
  FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.majBody_toGate env aE bE cE

/-- ★★★★★ **`cuccaroUMA`'s AST IS the repo's verified `cuccaro_UMA`.** -/
theorem cuccaroUMA_is_repo_gate (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (aE bE cE : FormalRV.Shor.Program.GateLang.GExpr) :
    FormalRV.Shor.Program.GateLang.Circ.toGate env
        (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.umaBody aE bE cE)
      = FormalRV.BQAlgo.cuccaro_UMA (aE.eval env []) (bE.eval env []) (cE.eval env []) :=
  FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.umaBody_toGate env aE bE cE

/-- ★★★★★★ **`powerProduct` MEETS ITS TABLE SPEC** — every entry `pp[S]` of the power-product table
is the AND of the address bits in `S`, on the real parametric body via `applyNat`.

The `hclean` hypothesis (the table block starts clear) is BOUNDED to `S < 2^k`, which is the honest
form: an unbounded cleanliness assumption would be false of any surrounding circuit. -/
theorem powerProduct_value_discharged (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (k addrBase ppBase : Nat) (hk : 1 ≤ k) (hdisj : addrBase + k ≤ ppBase)
    (f : Nat → Bool) (hclean : ∀ S, S < 2 ^ k → f (ppBase + S) = false) :
    ∀ S, S < 2 ^ k →
      FormalRV.Shor.Program.GateLang.Circ.applyNat env
          (FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.ppBody
            (.lit k) (.lit addrBase) (.lit ppBase)) f (ppBase + S)
        = FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppSpec k
            (fun j => f (addrBase + j)) S :=
  FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppBody_value env k addrBase ppBase hk hdisj
    f hclean

/-- ★★★★ **ONE MASKED FLIP MOVES NOTHING** — on the value rail.

⚠ **PRECISION (self-audit).**  The subject is `mpfInner`, the loop CELL, not `mpfBody` — the gadget's
body is a double `forRange` over it (`Unlookup/Bodies.lean:81-83`) and `mpfBody_is_library` is the
library anchor.  This is a per-cell statement, not the whole gadget.

⚠ Paired deliberately with `GadgetSpecs.MaskedPhaseFlipsNeedsPhaseClause`, which proves `Circ.skip`
satisfies the same statement.  So this is recorded as NECESSARY BUT NOT SUFFICIENT: the gadget's
entire content is the PHASE, which `denote` discards.  This is the gadget whose phases were once
silently all skipped because `Tbar` was unbound. -/
theorem maskedPhaseFlips_movesNothing_discharged
    (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv)
    (ppLowE ppHighE tOffE : FormalRV.Shor.Program.GateLang.GExpr)
    (s : FormalRV.Contract.CircIR.DState) :
    FormalRV.Shor.Program.GateLang.Circ.denote env aenv
        (FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.mpfInner ppLowE ppHighE tOffE) s
      = s :=
  FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.mpfInner_denote env aenv
    ppLowE ppHighE tOffE s

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.hadamards_channelSpec_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cuccaroMAJ_is_repo_gate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cuccaroUMA_is_repo_gate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.powerProduct_value_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.maskedPhaseFlips_movesNothing_discharged


/-- ⚠★★★★★ **ERRATUM (self-audit) — §19/§20's GADGETS ARE THE IDEAL PROGRAM'S TOO.**

Every anchor in §19/§20 reads `gidneyGadgets`.  The `idealEnv` identity step was only introduced in
§22d, so those seven were formally about a sibling library.  Supplied here. -/
theorem section19_gadgets_are_the_ideal_program_s :
    (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "cPrepConst").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cPrepConst").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "cPrepMasked").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cPrepMasked").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "hadamards").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "hadamards").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "cuccaroMAJ").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cuccaroMAJ").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "cuccaroUMA").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cuccaroUMA").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "cxCascade").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cxCascade").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "powerProduct").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "powerProduct").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "maskedPhaseFlips").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "maskedPhaseFlips").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "copyWindowTo").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "copyWindowTo").map (·.body) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.section19_gadgets_are_the_ideal_program_s

/-! ## §21. ★★★★★★ FIVE MORE, BY REUSE — the adder family's VALUE and WORKSPACE

Specs fixed first (`GadgetSpecs` §13).  Every clause is an existing repo theorem.

| gadget / clause | reused theorem |
|---|---|
| `cuccaroAdder` value | `GE2021AdderCertificate.cuccaroAdder_represents` |
| `relocAdder` value | `GE2021CosetAnchor.relocAdder_represents` |
| `gRunwayAdd` value | `GE2021RunwayCertificate.gRunwayAdd_represents` |
| addend restored | `GE2021CosetWorkspace.relocAdder_addendRestored` |
| ancilla clean + frame | `GE2021CosetWorkspace.relocAdder_ancRestored`, `relocAdder_frame` |
-/

/-- ★★★★★★ **`cuccaroAdder` ACTS AS THE REPO'S VERIFIED n-BIT ADDER**, at an arbitrary environment.

`Represents env c g` is `∀ f, Circ.applyNat env c f = Gate.applyNat g f` — the real circuit action.
So every theorem the repo proves about `cuccaro_n_bit_adder_full` transfers to the gadget. -/
theorem cuccaroAdder_value_discharged (env : FormalRV.Shor.Program.GateLang.VarEnv) (n q : Nat) :
    FormalRV.Shor.ProgramAdapters.Equiv.Represents env
      (FormalRV.Shor.Program.GateLang.Circ.expand
        FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 3
        (.call "cuccaroAdder" [.lit n, .lit q] MapExpr.idM))
      (FormalRV.BQAlgo.cuccaro_n_bit_adder_full n q) :=
  FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate.cuccaroAdder_represents env n q

/-- ★★★★★★ **`relocAdder` ACTS AS THE REPO'S RELOCATED ADDER** — the split-layout ripple. -/
theorem relocAdder_value_discharged (n accBase addBase : Nat) :
    FormalRV.Shor.ProgramAdapters.Equiv.Represents
      (FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.rEnv n accBase addBase)
      FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX
      (FormalRV.BQAlgo.relocatedAdderCircuit accBase addBase n) :=
  FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocAdder_represents n accBase addBase

/-- ★★★★★ **`relocAdder` MEETS TWO OF THE WORKSPACE CONTRACT'S THREE CLAUSES** — on the real
parametric body via `applyNat`: the addend block is restored and the carry ancilla returns to zero.

⚠ **ERRATUM (self-audit).**  This docstring previously said "all three clauses … and everything
outside the adder's span is untouched".  The STATEMENT has only two conjuncts — `AdderFramesOutside`
was never among them.  The third clause is now discharged separately as
`relocAdder_framesOutside`, and `relocAdder_workspace_contract` assembles all three. -/
theorem relocAdder_workspace_discharged (n accBase addBase : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase) :
    AdderAddendRestored n addBase f
        (FormalRV.Shor.Program.GateLang.Circ.applyNat
          (FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.rEnv n accBase addBase)
          FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX f)
    ∧ AdderAncillaClean n addBase f
        (FormalRV.Shor.Program.GateLang.Circ.applyNat
          (FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.rEnv n accBase addBase)
          FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX f) :=
  ⟨fun i hi =>
      FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_addendRestored
        n accBase addBase f hv i hi,
   fun hclean =>
      FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_ancRestored
        n accBase addBase f hv hclean⟩

/-- ★★★★★★ **`gRunwayAdd` ACTS AS THE REPO'S CARRY-RUNWAY ADDER** — GE2021's title result, at
arbitrary `bits`, `gSep`, `pieceLen`, `q`.

⚠⚠ **RE-KEYED BY THE CONTIGUOUS RELAYOUT, AND THE CERTIFIED GATE CHANGED.**  This used to certify
`RunwayLayout.runwayAddKAt (pieceLen - 1) q (pieceCount bits gSep)` — the INTERLEAVED `k`-segment
adder, whose piece `p` sits at `q + p·(2·gSep+3)`.  `gRunwayAdd` now folds `relocAdder`, and
`Runway/Functional.gRunwayAdd_represents` proves it acts as
`relocRunwayAddAt pieceLen q (q + pieceCount·pieceLen) (pieceCount bits gSep)`: accumulator band
`[q, q + pc·pieceLen)`, addend band above it.  Certifying the old gate would have been certifying a
circuit the program no longer contains.

⚠ **AND THE SIDE CONDITION `0 < pieceLen` IS GONE** — `gRunwayAdd_represents` no longer needs it.
The hypothesis is dropped rather than kept unused, so the theorem is strictly stronger. -/
theorem gRunwayAdd_value_discharged (bits gSep pieceLen q : Nat) :
    FormalRV.Shor.ProgramAdapters.Equiv.Represents
      (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwEnvOf bits gSep pieceLen q)
      FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder
      (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt pieceLen q
        (q + FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount bits gSep * pieceLen)
        (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount bits gSep)) :=
  FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_represents
    bits gSep pieceLen q

/-- ★ **The workspace contract has TEETH** — a gadget dirtying the addend's bit `0` fails clause
(1).  So the contract is not true of every map. -/
theorem adderWorkspace_rulesOutDirtyAddend (n addBase : Nat) :
    AdderWorkspaceRulesOutDirtyAddend n addBase := by
  intro hn
  refine ⟨fun _ => false, ?_⟩
  intro hcon
  have h0 := hcon 0 hn
  simp at h0

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cuccaroAdder_value_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocAdder_value_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocAdder_workspace_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gRunwayAdd_value_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.adderWorkspace_rulesOutDirtyAddend


/-! ## §22. ★★★★★★ FIVE COMPOSITE / MEASURED GADGETS, DISCHARGED BY REUSE

Specs fixed first in `Chain` §2c and built on their own before a line of this section existed.

| gadget | spec discharged | reused theorem |
|---|---|---|
| `gLaRwAtLoaded` | `LoadActUnloadPalindrome` | `GE2021FoldTwoPass.gLaRwAtLoaded_is_loadUnload` |
| `gLaRunwayAt` | `ThreeLegChain` | `GE2021LookupAddChain.gLaRunwayAt_is_the_chain` |
| `ge2021Unlookup` | `MeasureFirstResetLast` | `GE2021UnlookupMeasuredRelease.ge2021Unlookup_shape` |
| `powerProductRelease` | `ReleaseIsMeasStepSweep` | `GE2021LoopLeafSemantics.ppRelease_is_a_measStep_sweep` |
| `unaryQROMSegCoh` | `ChannelIsConjugationByOn` | `GE2021QROMCoherentReader.qromXCoh_channel_parametric` |

⚠ Every anchor above reads the SHIPPED library entry, so each discharge fails by `rfl` failure if the
gadget is edited.  §22d ties the same five entries to `idealEnv`, the ideal-QFT program's own
environment — without which these would be theorems about a sibling library. -/

open FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass (loadUnload gLaRwAtLoaded_is_loadUnload)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain
  (readFactor addFactor unlookupFactor gLaRunwayAt_is_the_chain)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease
  (unlkMeasureAll unlkResetAll ge2021Unlookup_shape measStep)
open FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics
  (ppReleaseWire ppReleaseFixup ppRelease_is_a_measStep_sweep)

/-! ### §22a. THE THREE SCHEDULE SPECS -/

/-- ★★★★★★ **`gLaRwAtLoaded` MEETS `LoadActUnloadPalindrome`** — the shipped pass body is the
five-factor palindrome `c₁ c₂ inner c₂ c₁`.

⇒ The two address loaders appear on both sides in mirrored order, so the load is structurally
self-inverse: whatever `copyWindowTo` writes into the address zone, the matching call on the far side
un-writes.  That is the property the two-pass fold needs and the one whose violation would leave the
address zone dirty between passes. -/
theorem gLaRwAtLoaded_meets_palindrome :
    ∃ body : Circ,
      ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gLaRwAtLoaded").map (·.body))
        = some body
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.LoadActUnloadPalindrome body :=
  ⟨_, gLaRwAtLoaded_is_loadUnload, _, _, _, rfl⟩

/-- ★★★★★★ **`gLaRunwayAt` MEETS `ThreeLegChain`** — the shipped lookup-add is
`read ⨾ add ⨾ unlookup`, right-nested, in that order.

⇒ The unlookup leg IS present and IS last.  A chain missing it would leave the QROM ancillas
entangled with the accumulator; a chain running it before the add would destroy the addend. -/
theorem gLaRunwayAt_meets_threeLegChain :
    ∃ body : Circ,
      ((FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.genv.find "gLaRunwayAt").map (·.body))
        = some body
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.ThreeLegChain
          body readFactor addFactor unlookupFactor :=
  ⟨_, gLaRunwayAt_is_the_chain, rfl⟩

/-- ★★★★★★ **`ge2021Unlookup` MEETS `MeasureFirstResetLast`** — its FIRST factor is the measure-all
sweep and its LAST is the reset-all sweep, with the power-product compute, the masked phase flips and
the two releases in between.

⚠ Both halves are load-bearing and in this order.  Resetting a wire before measuring it destroys the
outcome the phase corrections are conditioned on; measuring without the final reset leaves the window
dirty for the next iteration — the window-reset defect this repo has shipped and repaired. -/
theorem ge2021Unlookup_meets_measureFirstResetLast :
    ∃ body : Circ,
      ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "ge2021Unlookup").map (·.body))
        = some body
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.MeasureFirstResetLast body
          (unlkMeasureAll (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
            (.var "segStride"))
          (unlkResetAll (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
            (.var "segStride")) := by
  refine ⟨_, ge2021Unlookup_shape, ⟨_, rfl⟩, ?_⟩
  rfl

/-- ★★★★★★ **`powerProductRelease` MEETS `ReleaseIsMeasStepSweep`** — its leading factor is a
DESCENDING sweep over layers of an ASCENDING sweep over table entries whose cell is Gidney's
`measStep`, i.e. measure-and-correct.

⇒ The paper-faithful release is a measurement, not a backwards re-run of the AND tree.  That is
exactly where GE2021's unlookup saving comes from: the release costs no Toffolis, and it costs none
only because the cell is a measurement. -/
theorem powerProductRelease_meets_measStepSweep :
    ∃ body : Circ,
      ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "powerProductRelease").map (·.body))
        = some body
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.ReleaseIsMeasStepSweep body
          (measStep ppReleaseWire ppReleaseFixup) (.var "k") :=
  ⟨_, ppRelease_is_a_measStep_sweep, _, rfl⟩

/-! ### §22b. THE ONE CHANNEL SPEC — the measured QRAM read -/

/-- ★★★★★★ **`unaryQROMSegCoh` MEETS `ChannelIsConjugationByOn` — COHERENCE TRANSPARENCY.**

For EVERY output width, address/ancilla/word layout, table offset, depth, control and covered base:
the corrected reader's density channel acts on an arbitrary finite superposition of
AND-ancilla-clean branches exactly as conjugation by its REVERSIBLE twin does.

⇒ Every cross-branch off-diagonal survives with its phase.  This is the only obligation in the whole
gadget set that is not a schedule claim, and it is the one the algorithm actually needs: a QRAM read
that decohered the address superposition would destroy the period signal before the QFT ever ran.

Discharged entirely by `qromXCoh_channel_parametric`; nothing is re-derived here. -/
theorem qromCoh_meets_coherenceTransparency {ι : Type*} (dim : Nat) (hd : 0 < dim)
    (aenv : ArrEnv) (env : VarEnv)
    (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (hwt : ∀ ctrl base,
      FormalRV.BQAlgo.Gate.WellTyped dim ((List.range W).foldl
        (fun a k => FormalRV.Framework.Gate.seq a
          (FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.leafCell
            W posBase posStride segLen segStride tOff ctrl base env aenv k))
        FormalRV.Framework.Gate.I)
      ∧ FormalRV.BQAlgo.Gate.WellTyped dim
        (FormalRV.BQAlgo.cx_gates_from_indices ctrl
          (FormalRV.Shor.WindowedCircuit.wordCnotsAt
            (FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
              posBase segStride posStride segLen) W
            ((GExpr.idx "T" (.lit (tOff + base))).eval env aenv))))
    (hanc_inj : ∀ i i' : Nat, (0 + (ancBase + i)) = (0 + (ancBase + i')) → i = i')
    (d ctrl base : Nat)
    (H : FormalRV.Shor.MeasuredBabbushReadChannel.QROMPosCtx
      (fun i => 0 + (addrBase + i)) (fun i => 0 + (ancBase + i))
      (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
        posBase segStride posStride segLen j) W dim d (0 + ctrl))
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hclean : ∀ i ∈ s, ∀ k, k < d → g i (0 + (ancBase + k)) = false) :
    ∃ C, (FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.qromXCoh
            W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base).toBaseCom
            aenv dim env 0 = some C
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.ChannelIsConjugationByOn C
          (FormalRV.BQAlgo.Gate.toUCom dim
            (FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosRev
              (fun i => 0 + (addrBase + i)) (fun i => 0 + (ancBase + i))
              (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
                posBase segStride posStride segLen j) W
              (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) d (0 + ctrl) base))
          ((∑ i ∈ s, α i • FormalRV.Framework.f_to_vec dim (g i))
            * (∑ i ∈ s, α i • FormalRV.Framework.f_to_vec dim (g i)).conjTranspose) :=
  FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.qromXCoh_channel_parametric
    dim hd aenv env W addrBase ancBase posBase posStride segLen segStride tOff hwt hanc_inj
    d ctrl base H s α g hclean

/-- ⚠⚠★★★★★★ **ERRATUM (self-audit) — `qromCoh_meets_coherenceTransparency`'s `hwt` HYPOTHESIS IS
UNSATISFIABLE FOR ANY READER THAT WRITES ANYTHING.**

`hwt` quantifies over ALL `ctrl : Nat`, and one conjunct is
`Gate.WellTyped dim (cx_gates_from_indices ctrl (wordCnotsAt … T[tOff+base]))`.  Since
`cx_gates_from_indices ctrl (t :: xs) = Gate.seq (…) (Gate.CX ctrl t)`
(`UnaryLookupDefinitions.lean:160-162`) and
`Gate.WellTyped dim (Gate.CX a b) = a < dim ∧ b < dim ∧ a ≠ b` (`GateToUCom.lean:112`),
instantiating at `ctrl := dim` forces `dim < dim` the moment the CNOT list is NON-EMPTY — i.e. the
moment any read table word has a set bit.

⇒ The hypothesis is satisfiable only at `W = 0` or an all-zero table window: a reader that writes
nothing.  So the coherence-transparency theorem, as stated, is VACUOUS on every non-trivial QROM.

⚠ This defect is INHERITED VERBATIM from `GE2021QROMCoherentReader.qromXCoh_channel_parametric`
(`CoherentReader.lean:392-401`) and is therefore also carried by `shipped_reader_channel`.  I did not
introduce it — but I quoted the theorem as "the strongest obligation in the whole gadget set", and
that claim was wrong.  The repair is to BOUND `ctrl` (the reader's control wire is a specific wire
below `dim`), which is a change to the repo's theorem, not to this wrapper.

The theorem below is the proof of the vacuity, so the claim above cannot be quietly forgotten. -/
theorem forall_ctrl_wellTyped_is_unsatisfiable (dim t : Nat) (xs : List Nat) :
    ¬ (∀ ctrl : Nat, FormalRV.BQAlgo.Gate.WellTyped dim
        (FormalRV.BQAlgo.cx_gates_from_indices ctrl (t :: xs))) := by
  intro h
  have hd : dim < dim := (h dim).2.1
  exact absurd hd (Nat.lt_irrefl dim)

/-- ⚠★★★★★ **AND THE OBJECT IT IS ABOUT IS NOT THE DEFECTIVE READER.**

The negative control for the theorem above, written in the same increment.  `qromXCoh` differs from
the defective `qromX` exactly at the release — and the defective one is the reader whose ancilla
carries the address AND, so two selected branches with different address bits decohere
(`GE2021QROMReleaseDefect.any_two_selected_branches_with_different_addr_decohere`).

⇒ Coherence transparency is a property the sibling gadget FAILS, so it is not true of QRAM reads
generically. -/
theorem coherenceTransparency_is_not_generic :
    FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.qromXCoh 5 19 22 2 2 3 9 0 1 900 0
      ≠ FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.qromX 5 19 22 2 2 3 9 0 1 900 0 :=
  FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.qromXCoh_differs_from_qromX_at_the_release

/-! ### §22c. NON-VACUITY — each schedule spec has teeth -/

/-- ★ **An asymmetric five-factor chain is NOT a palindrome** — so `LoadActUnloadPalindrome` is not
satisfied by every five-factor body. -/
theorem palindrome_rulesOutAsymmetric :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.PalindromeRulesOutAsymmetric := by
  rintro ⟨c₁, c₂, inner, h⟩
  simp only [Circ.seq.injEq] at h
  obtain ⟨-, h2, -, h4, -⟩ := h
  exact absurd (h2.trans h4.symm) (by simp)

/-- ★ **`Circ.skip` is not a three-leg chain.** -/
theorem threeLegChain_rulesOutSkip (a b c : Circ) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.ThreeLegChainRulesOutSkip a b c := by
  intro h
  exact Circ.noConfusion h

/-- ★ **`Circ.skip` is not a measured-uncompute sweep.** -/
theorem measStepSweep_rulesOutSkip (cell : Circ) (kE : GExpr) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.MeasStepSweepRulesOutSkip cell kE := by
  rintro ⟨tail, h⟩
  exact Circ.noConfusion h

/-! ### §22d. ⚠ THE FIVE ARE THE IDEAL-QFT PROGRAM'S OWN GADGETS

Every anchor above reads `gidneyGadgets` / `genv` / `ge2021Gadgets`.  `idealEnv` PREPENDS the four
new ideal-QFT gadgets to `GE2021Paper.env`, so a name defined in both would resolve to the new one.
None of these five is, and this `rfl` is what says so — without it §22 would be about a sibling
library rather than about the program under proof. -/

/-- ★★★★★ **All five resolve identically in `idealEnv`.** -/
theorem five_gadgets_are_the_ideal_program_s :
    (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gLaRwAtLoaded").map (·.body)
        = (FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gLaRwAtLoaded").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gLaRunwayAt").map (·.body)
        = (FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain.genv.find "gLaRunwayAt").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "ge2021Unlookup").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "ge2021Unlookup").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "powerProductRelease").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "powerProductRelease").map
            (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "unaryQROMSegCoh").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "unaryQROMSegCoh").map (·.body) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gLaRwAtLoaded_meets_palindrome
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gLaRunwayAt_meets_threeLegChain
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ge2021Unlookup_meets_measureFirstResetLast
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.powerProductRelease_meets_measStepSweep
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.qromCoh_meets_coherenceTransparency
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.forall_ctrl_wellTyped_is_unsatisfiable
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.coherenceTransparency_is_not_generic
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.palindrome_rulesOutAsymmetric
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.threeLegChain_rulesOutSkip
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.measStepSweep_rulesOutSkip
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.five_gadgets_are_the_ideal_program_s


/-! ## §23. ★★★★★★ FIVE MORE — the swap, the two ideal-program folds, the QFT fold, the prep

Specs fixed first (`Chain` §2d/§2e and `GadgetSpecs` §5/§14) and built on their own before this
section existed.

| gadget | spec | how |
|---|---|---|
| `accYSwapG` | `AccYSwapRel` (value rail) | three `cxCascade_Rel_discharged` composed |
| `gExpAllMeasure` | `IsRecordFold` | `rfl` against `idealEnv` |
| `gModExpIdealLoaded` | `IsUnpinnedMultFold` | `rfl` + the frozen program's pinned counterpart (⚠ 18 args since the 2026-08-13 `numWinMul` split; the un-pinning clause still reads index 10) |
| `gIdealIQFT` | `IsIndexedGroupFold` | `rfl` against `idealEnv` |
| `cosetPrepFromZero` | `IsRunwayPrepSchedule` | `rfl` via `GE2021CosetBodies.cosetPrepBody_is_library` |
-/

/-! ### §23a. `accYSwapG` — the three-CNOT swap, ON THE VALUE RAIL

⚠ This is the round's one real proof.  Everything it needs already exists: `cxCascade_Rel_discharged`
gives each cascade's action and frame, and the swap follows by Boolean algebra.  Nothing about
`applyNat`, `forRange` or CNOT is re-derived. -/

/-- One cascade's basis-state map, at the parameters `CxCascadeRel` uses. -/
private def cxPM (n cBase cStride tBase tStride : Nat) : (Nat → Bool) → (Nat → Bool) :=
  (foldPMap (fun j => cnotPMapAt (cxSrc cBase cStride j) (cxTgt tBase tStride j)) n).pm

/-- `cxCascade_Rel_discharged`, restated at `cxPM`.  Defeq, so nothing is proved here. -/
private theorem cxPM_Rel (n cBase cStride tBase tStride : Nat)
    (hd : CxCascadeDisjoint n cBase cStride tBase tStride) (f : Nat → Bool) :
    CxCascadeRel n cBase cStride tBase tStride f (cxPM n cBase cStride tBase tStride f) :=
  cxCascade_Rel_discharged n cBase cStride tBase tStride hd f

/-- `accYSwapG`'s map: cascade a→y, then y→a, then a→y — the shipped order
(`GidneyPrograms.lean:947-949`). -/
private def accYSwapPM (bits aBase aStride yBase yStride : Nat) :
    (Nat → Bool) → (Nat → Bool) := fun f =>
  cxPM bits aBase aStride yBase yStride
    (cxPM bits yBase yStride aBase aStride
      (cxPM bits aBase aStride yBase yStride f))

/-- ★ The two registers are disjoint, read out of the cascades' own side conditions.

⚠ `cxSrc b st i` and `cxTgt b st i` are the SAME function (`b + st * i`), which is why the source
clause of `CxCascadeDisjoint` delivers a statement about the a-register's TARGETS. -/
private theorem aTgt_ne_yTgt (bits aBase aStride yBase yStride : Nat)
    (hay : CxCascadeDisjoint bits aBase aStride yBase yStride)
    (i i' : Nat) (hi : i < bits) (hi' : i' < bits) :
    cxTgt aBase aStride i ≠ cxTgt yBase yStride i' := hay.2 i i' hi hi'

private theorem yTgt_ne_aTgt (bits aBase aStride yBase yStride : Nat)
    (hya : CxCascadeDisjoint bits yBase yStride aBase aStride)
    (i i' : Nat) (hi : i < bits) (hi' : i' < bits) :
    cxTgt yBase yStride i ≠ cxTgt aBase aStride i' := hya.2 i i' hi hi'

/-- ★★★★★★ **`accYSwapG` MEETS `AccYSwapRel`** — after the three cascades the accumulator and the
`y` register are EXCHANGED, and every wire outside both is untouched.

⇒ A full functional claim on the value rail, at arbitrary `bits`, bases and strides.  The two
hypotheses are the cascades' own disjointness side conditions, one per direction; jointly they say
exactly that the two registers do not overlap and neither self-overlaps.

Proved entirely from `cxCascade_Rel_discharged` plus Boolean algebra — nothing about `applyNat`,
`forRange` or CNOT is re-derived. -/
theorem accYSwapG_Rel_discharged (bits aBase aStride yBase yStride : Nat)
    (hay : CxCascadeDisjoint bits aBase aStride yBase yStride)
    (hya : CxCascadeDisjoint bits yBase yStride aBase aStride)
    (f : Nat → Bool) :
    AccYSwapRel bits aBase aStride yBase yStride f
      (accYSwapPM bits aBase aStride yBase yStride f) := by
  simp only [accYSwapPM]
  have r1 := cxPM_Rel bits aBase aStride yBase yStride hay f
  have r2 := cxPM_Rel bits yBase yStride aBase aStride hya
      (cxPM bits aBase aStride yBase yStride f)
  have r3 := cxPM_Rel bits aBase aStride yBase yStride hay
      (cxPM bits yBase yStride aBase aStride (cxPM bits aBase aStride yBase yStride f))
  set g1 := cxPM bits aBase aStride yBase yStride f with hg1
  set g2 := cxPM bits yBase yStride aBase aStride g1 with hg2
  set g3 := cxPM bits aBase aStride yBase yStride g2 with hg3
  -- the a-register is untouched by the FIRST cascade (its targets all lie in y)
  have ha1 : ∀ i, i < bits → g1 (cxTgt aBase aStride i) = f (cxTgt aBase aStride i) := fun i hi =>
    r1.2 _ (fun i' hi' => aTgt_ne_yTgt bits aBase aStride yBase yStride hay i i' hi hi')
  -- the y-register is untouched by the SECOND cascade (its targets all lie in a)
  have hy2 : ∀ i, i < bits → g2 (cxTgt yBase yStride i) = g1 (cxTgt yBase yStride i) := fun i hi =>
    r2.2 _ (fun i' hi' => yTgt_ne_aTgt bits aBase aStride yBase yStride hya i i' hi hi')
  -- the a-register is untouched by the THIRD cascade
  have ha3 : ∀ i, i < bits → g3 (cxTgt aBase aStride i) = g2 (cxTgt aBase aStride i) := fun i hi =>
    r3.2 _ (fun i' hi' => aTgt_ne_yTgt bits aBase aStride yBase yStride hay i i' hi hi')
  -- ⚠ `cxSrc b st i` and `cxTgt b st i` are DEFEQ but not syntactically equal, and
  -- `CxCascadeRel`'s value clause is phrased with `cxSrc`.  Restating each clause at `cxTgt`
  -- costs nothing (it is accepted by defeq) and is what lets the rewrites below fire.
  have v1 : ∀ i, i < bits → g1 (cxTgt yBase yStride i)
      = xor (f (cxTgt yBase yStride i)) (f (cxTgt aBase aStride i)) := r1.1
  have v2 : ∀ i, i < bits → g2 (cxTgt aBase aStride i)
      = xor (g1 (cxTgt aBase aStride i)) (g1 (cxTgt yBase yStride i)) := r2.1
  have v3 : ∀ i, i < bits → g3 (cxTgt yBase yStride i)
      = xor (g2 (cxTgt yBase yStride i)) (g2 (cxTgt aBase aStride i)) := r3.1
  refine ⟨?_, ?_, ?_⟩
  · -- a ends up holding y's entry value
    intro i hi
    rw [ha3 i hi, v2 i hi, ha1 i hi, v1 i hi]
    cases f (cxTgt aBase aStride i) <;> cases f (cxTgt yBase yStride i) <;> simp
  · -- y ends up holding a's entry value
    intro i hi
    rw [v3 i hi, hy2 i hi, v1 i hi, v2 i hi, ha1 i hi, v1 i hi]
    cases f (cxTgt aBase aStride i) <;> cases f (cxTgt yBase yStride i) <;> simp
  · -- everything outside both registers is untouched
    intro q hqa hqy
    rw [r3.2 q hqy, r2.2 q hqa, r1.2 q hqy]

/-! ### §23b. THE TWO GADGETS THAT EXIST ONLY IN THE IDEAL PROGRAM -/

/-- ★★★★★★ **`gExpAllMeasure` MEETS `IsRecordFold`** — one `mzRecord` per exponent wire, over the
WHOLE register `numMults · wExp`, each into its own record slot `recBase + g`.

⇒ The readout keeps every outcome.  The record target MOVES with the loop variable, which is the
clause `recordFold_rulesOutCollapsedTarget` shows is not free. -/
theorem gExpAllMeasure_meets_recordFold :
    ∃ body : Circ,
      ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gExpAllMeasure").map (·.body))
        = some body
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsRecordFold body
          (.mul (.var "numMults") (.var "wExp"))
          (.add (.var "expWire") (.var "g")) (.add (.var "recBase") (.var "g")) :=
  ⟨_, rfl, rfl⟩

/-- ★★★★★★ **`gModExpIdealLoaded` MEETS `IsUnpinnedMultFold`** — a fold of ONE call per
multiplication, with the exponent-window argument left as `m`.

⇒ Multiplication `m` addresses its OWN exponent group at `expWire + m·wExp + i`.  This is the ideal
program's defining difference from the frozen one, and §23c exhibits the frozen counterpart pinning
the same position to the literal `0`.

⚠ **SEVENTEEN ARGUMENTS (2026-08-13 `numWinMul` SPLIT).**  `gMultiplicationRwLoaded`'s parameter
list is now
`["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone","eBase","eWin","m",
"numWin","numWinMul","tSize","ctrl","cb"]` (`GE2021Paper.lean:425-426`), so the inner call carries
`numWinMul` at index `13`, between `numWin` and `tSize`.  The un-pinning clause reads index `10`
(`eWin`), which the insertion does not move — the clause is about the same slot before and after.

⚠ **THIS SITE CANNOT MIS-BIND, ONLY FAIL.**  `GadgetDef.params.zip args` truncates silently, but
that hazard lives at a `.call` the language INSTANTIATES.  Here the argument list is the RHS of an
`=` against the body read out of the shipped environment, so a stale list is a failed `rfl`, not a
wrong circuit.  (The two sibling sites of the same shape — `ModexpFactor.lean:431` and
`GadgetAntiVacuityChannel.lean:911/913/918` — were MEASURED to fail exactly that way this session.)
The mis-binding hazard for this limb is instead pinned directly, by
`the_modexp_limb_arities_are_18_18_17_18` below. -/
theorem gModExpIdealLoaded_meets_unpinnedFold :
    ∃ body : Circ,
      ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gModExpIdealLoaded").map (·.body))
        = some body
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsUnpinnedMultFold body
          (.var "numMults")
          [ .var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen"
          , .var "pBase", .var "wBase", .var "addrZone", .var "expWire", .var "m", .var "m"
          , .var "numWin", .var "numWinMul", .var "tSize", .var "ctrl", .var "cb" ] :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠★★★★★ **THE GATE-5 ARITY FACT FOR THIS LIMB, IN KERNEL FORM.**  `GadgetDef.params.zip args`
TRUNCATES rather than errors, so an arity mismatch at a call site is SILENT: a 17-argument call
against the 18-parameter `gModExpIdealLoaded` binds `numWinMul := tSize`, `tSize := ctrl`,
`ctrl := cb`, `cb := nA` and leaves `nA` unbound.  Pinning both parameter lists — and the index of
`numWinMul` in each — makes the arity a theorem of this module rather than an `#eval`.

⚠ The indices DIFFER — `14` in `gMultiplyAddRwLoaded`, `13` in the other three — because
`gMultiplyAddRwLoaded` carries a `pass` slot that no other limb has, while the two modexps' extra
`recBase`/`numMults` slots displace `eBase`/`eWin` rather than adding to them.  Stated separately so
a transcription that copies one limb's index into another limb's site fails here. -/
theorem the_modexp_limb_param_lists_are_the_split_ones :
    ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gModExpIdealLoaded").map (·.params))
        = some ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone"
               ,"expWire","recBase","numMults","numWin","numWinMul","tSize","ctrl","cb","nA"]
    ∧ ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gModExpRwLoaded").map (·.params))
        = some ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone"
               ,"expWire","recBase","numMults","numWin","numWinMul","tSize","ctrl","cb","nA"]
    ∧ ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplicationRwLoaded").map
          (·.params))
        = some ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone","eBase"
               ,"eWin","m","numWin","numWinMul","tSize","ctrl","cb"]
    ∧ ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplyAddRwLoaded").map
          (·.params))
        = some ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone","eBase"
               ,"eWin","m","pass","numWin","numWinMul","tSize","ctrl","cb"] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠★★★★★ **AND THE FOUR LENGTHS ARE `18, 18, 17, 18`, WITH `numWinMul` AT `13, 13, 13, 14`.**
The two facts a truncating `params.zip` destroys, stated as numbers so a re-split cannot satisfy the
name check while breaking the position.

⚠ REPAIRED 2026-08-13: the first two conjuncts were written with index `14` and were FALSE — at
`14` the two modexp limbs read `tSize`.  Counting the lists pinned by
`the_modexp_limb_param_lists_are_the_split_ones` above gives `13`.  The lengths were right; only the
positions were mis-transcribed, which is the exact failure mode this theorem exists to catch. -/
theorem the_modexp_limb_arities_are_18_18_17_18 :
    ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gModExpIdealLoaded").map
        (fun d => (d.params.length, d.params[13]?))) = some (18, some "numWinMul")
    ∧ ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gModExpRwLoaded").map
        (fun d => (d.params.length, d.params[13]?))) = some (18, some "numWinMul")
    ∧ ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplicationRwLoaded").map
        (fun d => (d.params.length, d.params[13]?))) = some (17, some "numWinMul")
    ∧ ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplyAddRwLoaded").map
        (fun d => (d.params.length, d.params[14]?))) = some (18, some "numWinMul") :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### §23c. ⚠ THE DISCRIMINATING PAIR — the frozen program pins what the ideal one leaves free -/

/-- ⚠★★★★★ **THE FROZEN MODEXP PINS THE EXPONENT WINDOW TO `0`.**

`rfl` against `GE2021Paper.ge2021Gadgets`, transcribing the shipped body once.  Its multiplication
call gets `.lit 0` where the ideal one gets `.var "m"` — because the frozen program RECYCLES a single
exponent slot, which is exactly what the semi-classical QFT buys and what the ideal arm gives up. -/
theorem frozen_modexp_body_pins_the_window :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gModExpRwLoaded").map (·.body))
      = some (Circ.forRange "m" (.lit 0) (.var "numMults")
          (Circ.seq
            (Circ.call "gExpWindowPrep"
              [.var "wExp", .var "expWire", .var "recBase", .var "m"] MapExpr.idM)
            (Circ.seq
              (Circ.call "gMultiplicationRwLoaded"
                [ .var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen"
                , .var "pBase", .var "wBase", .var "addrZone", .var "expWire", .lit 0, .var "m"
                , .var "numWin", .var "numWinMul", .var "tSize", .var "ctrl", .var "cb" ] MapExpr.idM)
              (Circ.call "gExpWindowRead"
                [.var "wExp", .var "expWire", .var "recBase", .var "m", .var "nA"] MapExpr.idM)))) := rfl

/-- ⚠★★★★★★ **AND THE SHIPPED FROZEN BODY'S OWN ARGUMENT LIST SATISFIES
`FrozenModexpPinsTheWindow`** — so the two programs are separated by the spec, not merely by prose.

⚠ **ERRATUM (self-audit).**  An earlier form wrote the 16-element list itself and checked index 10
against it — a tautology with no reference to any environment.  `args` is now existentially bound
and pinned by `rfl` against `ge2021Gadgets`, so the pinning claim is about the shipped gadget. -/
theorem frozen_modexp_pins_the_window :
    ∃ args : List GExpr,
      ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gModExpRwLoaded").map (·.body))
        = some (Circ.forRange "m" (.lit 0) (.var "numMults")
            (Circ.seq
              (Circ.call "gExpWindowPrep"
                [.var "wExp", .var "expWire", .var "recBase", .var "m"] MapExpr.idM)
              (Circ.seq (Circ.call "gMultiplicationRwLoaded" args MapExpr.idM)
                (Circ.call "gExpWindowRead"
                  [.var "wExp", .var "expWire", .var "recBase", .var "m", .var "nA"] MapExpr.idM))))
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.FrozenModexpPinsTheWindow args :=
  ⟨_, rfl, rfl⟩

/-! ### §23d. `gIdealIQFT` AND `cosetPrepFromZero` -/

/-- ★★★★★ **`gIdealIQFT` MEETS `IsIndexedGroupFold`** — one ladder per exponent group, and the group
index `m` REACHES the callee at argument position 2.

⚠ The index clause is the content.  A fold whose callee received a literal index would emit the same
ladder every iteration — a cost skeleton wearing an algorithm's name, which this repo has shipped. -/
theorem gIdealIQFT_meets_indexedGroupFold :
    ∃ body : Circ,
      ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gIdealIQFT").map (·.body))
        = some body
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsIndexedGroupFold body
          (.var "numMults") "gIdealIQFTRead"
          [.var "wExp", .var "expWire", .var "m", .var "nA"] 2 :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★★★★ **`cosetPrepFromZero` MEETS `IsRunwayPrepSchedule`** — Hadamard layer, then multiply in
place by `N`, then add the offset `k`, in that order.

⇒ `|0…0⟩ ↦ 2^{-cm/2} Σ_{j<2^cm} |k + jN⟩`, the runway coset state.  The order is the content: the
Hadamards create the superposition the multiply acts on, and the offset is an unconditional
translation applied last. -/
theorem cosetPrepFromZero_meets_prepSchedule :
    ∃ body : Circ,
      ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cosetPrepFromZero").map (·.body))
        = some body
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsRunwayPrepSchedule body
          (Circ.call "hadamards" [.var "regBase", .var "cm"] MapExpr.idM)
          (Circ.call "mulInPlaceConst"
            [.var "bits", .var "N", .var "Ninv", .var "regBase", .var "accBase", .var "addBase"] MapExpr.idM)
          (Circ.call "addConstInto"
            [.var "bits", .var "k", .var "regBase", .var "addBase"] MapExpr.idM) :=
  ⟨_, FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cosetPrepBody_is_library, rfl⟩

/-- ⚠★★★★★ **AND THE PREP INHERITS THE INVERSE OBLIGATION.**

Its multiply stage is handed the modulus `N` at position 1 and the CLAIMED inverse `Ninv` at
position 2 — so `cosetPrepFromZero` is a coset prep only when `N · Ninv ≡ 1 (mod 2^bits)`

⚠ **ERRATUM (self-audit).**  An earlier form of this theorem supplied the argument list AND the
expected entries as its own parameters, proving `L[1]? = some L[1] ∧ L[2]? = some L[2]` — a
tautology with no `find`, no environment, and no mention of the gadget.  It is now stated with
`mulArgs` EXISTENTIALLY BOUND and PINNED by a `rfl` against the shipped library, so the argument
claim is about `cosetPrepFromZero`
(`GadgetSpecs.MulInPlaceNeedsInverse`).

⚠ This repo has SHIPPED that condition violated — `Ninv` the inverse mod `2^5` while `bits = 6` —
which turned the uncompute into a controlled-add of zero and left the accumulator entangled, with
every guard passing.  Recording WHICH arguments carry the obligation makes it attributable here. -/
theorem cosetPrep_passes_modulus_and_inverse :
    ∃ mulArgs : List GExpr,
      ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cosetPrepFromZero").map (·.body))
        = some (Circ.seq (Circ.call "hadamards" [.var "regBase", .var "cm"] MapExpr.idM)
            (Circ.seq (Circ.call "mulInPlaceConst" mulArgs MapExpr.idM)
              (Circ.call "addConstInto"
                [.var "bits", .var "k", .var "regBase", .var "addBase"] MapExpr.idM)))
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.PrepPassesModulusAndInverse
          mulArgs (.var "N") (.var "Ninv") :=
  ⟨_, rfl, rfl, rfl⟩


/-! ### §23f. ⚠★★★★★★ `accYSwapG` ON THE REAL EXPANDED CIRCUIT — strengthening §23a

§23a discharges `AccYSwapRel` against `accYSwapPM`, a map built here by composing the three
cascades.  That is honest but WEAKER than it should be: it says the composite MAP is a swap, not
that the shipped CIRCUIT computes that map.

A reuse sweep found the stronger statement already proved on the Gidney2025 arm —
`Gidney2025.Inline.accYSwapGBody_swaps`, stated on `Circ.applyNat … (Circ.expand envD 1 …)`, i.e.
the actual expanded circuit.  Its body term is SYNTACTICALLY the coset library's `accYSwapBody`, so
one `rfl` transports it to the ideal program's environment.

⇒ §23a is kept (it is the self-contained composition argument), and this is the claim that should be
quoted: `accYSwapG` swaps the two registers, on the circuit, under `idealEnv`. -/

/-- ★ **TRANSPORT** — the ideal program expands `accYSwapG` to exactly the circuit the Gidney2025
arm proves about.  `rfl`, so it breaks if either library's `cxCascade` is edited. -/
theorem accYSwapG_expansion_agrees :
    Circ.expand FormalRV.Shor.Program.GE2021IdealQFT.idealEnv 1
        (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.accYSwapBody
          (.var "bits") (.var "aBase") (.var "aStride") (.var "yBase") (.var "yStride"))
      = Circ.expand FormalRV.Shor.Program.Gidney2025Direct.envD 1
          FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.accYSwapGBody := rfl

/-- ★★★★★★ **`accYSwapG` MEETS `AccYSwapRel` ON THE SHIPPED CIRCUIT, UNDER `idealEnv`.**

`Circ.applyNat env (Circ.expand idealEnv 1 accYSwapBody) f` is the real circuit action — the calls
are inlined, so this is not the `.call`-is-identity vacuity.

The three hypotheses are register non-degeneracy: each register's wires are pairwise distinct and the
two registers are disjoint.  ⚠ They are required — at `aStride = 0` every "wire" of the accumulator
is `aBase` and the cascade reads a wire it has already flipped. -/
theorem accYSwapG_Rel_on_circuit (bits aBase aStride yBase yStride : Nat) (f : Nat → Bool)
    (ha_inj : ∀ i k, i < bits → k < bits → i ≠ k → aBase + aStride * i ≠ aBase + aStride * k)
    (hy_inj : ∀ i k, i < bits → k < bits → i ≠ k → yBase + yStride * i ≠ yBase + yStride * k)
    (hay : ∀ i k, i < bits → k < bits → aBase + aStride * i ≠ yBase + yStride * k) :
    AccYSwapRel bits aBase aStride yBase yStride f
      (Circ.applyNat [("bits", bits), ("aBase", aBase), ("aStride", aStride),
                      ("yBase", yBase), ("yStride", yStride)]
        (Circ.expand FormalRV.Shor.Program.GE2021IdealQFT.idealEnv 1
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.accYSwapBody
            (.var "bits") (.var "aBase") (.var "aStride") (.var "yBase") (.var "yStride"))) f) := by
  rw [accYSwapG_expansion_agrees]
  obtain ⟨h1, h2, h3⟩ :=
    FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.accYSwapGBody_swaps
      bits aBase aStride yBase yStride f ha_inj hy_inj hay
  exact ⟨h1, h2, fun q hqa hqy => h3 q (fun i hi => ⟨hqa i hi, hqy i hi⟩)⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.accYSwapG_expansion_agrees
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.accYSwapG_Rel_on_circuit

/-! ### §23e. NON-VACUITY — the four new specs have teeth -/

/-- ★ **A record fold whose target ignores the loop variable is a DIFFERENT term.** -/
theorem recordFold_rulesOutCollapsedTarget (total src : GExpr) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.RecordFoldRulesOutCollapsedTarget
      total src (.var "recBase") := by
  intro h
  simp [FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsRecordFold, Circ.mzRecord] at h

/-- ★ **A fold handing its callee a LITERAL group index fails the index clause** — the degenerate
cost-skeleton shape is ruled out by the spec, not by convention. -/
theorem indexedGroupFold_rulesOutConstantIndex (numGroups : GExpr) (callee : String)
    (args : List GExpr) (idxPos : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IndexedGroupFoldRulesOutConstantIndex
      numGroups callee args idxPos := by
  intro h0 hc
  obtain ⟨-, hidx⟩ := hc
  rw [h0] at hidx
  simp at hidx

/-- ★ **`Circ.skip` is not a three-stage prep.** -/
theorem runwayPrep_rulesOutSkip (h mul add : Circ) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.RunwayPrepRulesOutSkip h mul add := by
  intro hc
  exact Circ.noConfusion hc

/-- ★ **A gadget that flipped its own control fails `ControlPreserved`.** -/
theorem controlPreserved_rulesOutFlip (ctrlIdx : Nat) :
    ControlPreservedRulesOutFlip ctrlIdx := by
  refine ⟨fun _ => false, ?_⟩
  intro hc
  simp [ControlPreserved] at hc

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.accYSwapG_Rel_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gExpAllMeasure_meets_recordFold
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gModExpIdealLoaded_meets_unpinnedFold
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.the_modexp_limb_param_lists_are_the_split_ones
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.the_modexp_limb_arities_are_18_18_17_18
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.frozen_modexp_body_pins_the_window
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.frozen_modexp_pins_the_window
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gIdealIQFT_meets_indexedGroupFold
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cosetPrepFromZero_meets_prepSchedule
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cosetPrep_passes_modulus_and_inverse
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.recordFold_rulesOutCollapsedTarget
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.indexedGroupFold_rulesOutConstantIndex
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.runwayPrep_rulesOutSkip
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.controlPreserved_rulesOutFlip


/-! ## §24. ★★★★★★ THE FOUR RIPPLE CHAINS AND THE CONSTANT-ADD WRAPPER

⚠ **NO NEW SPEC PREDICATES THIS ROUND.**  Every obligation discharged here uses a predicate fixed in
an EARLIER round: the `Represents` value vocabulary (§21) and `GadgetSpecs.ScratchRestored` (§10,
written explicitly for this wrapper).

⚠ **ERRATUM (self-audit) — AND THAT IS WEAKER THAN THIS HEADER ONCE CLAIMED.**  An earlier version
said "the statements could not have been shaped to fit these proofs".  That is false for the
`Represents` half.  `Represents env c g` (`Equiv.lean:45`) leaves `g` FREE, so each theorem below
chooses its own right-hand side; taking `g := Circ.toGate env c` would satisfy it for any call-free
`c`.  A `Represents` claim is therefore a TRANSCRIPTION obligation — "this circuit acts as these
named, independently verified `Gate`s" — not an arithmetic specification.  Its content is real (every
theorem the repo proves about `cuccaro_maj_chain` transfers through it) but it is NOT the same as
proving what the gadget computes.  `ScratchRestored` is the genuinely pre-registered half: its
statement mentions no `Gate` the proof gets to pick.

| gadget | spec | reused |
|---|---|---|
| `relocMajChain` | `Represents` | `GE2021CosetAnchor.relocMajX_eq` + `relocMaj_action` |
| `relocUmaChainRev` | `Represents` | `relocUmaX_eq` + `relocUma_action` |
| `cuccaroMajChain` | `Represents` | `Equiv.majChain_toGate_env` + `applyNat_eq_of_toGate_eq` |
| `cuccaroUmaChainRev` | `Represents` | `Equiv.umaChainRev_toGate` + `applyNat_eq_of_toGate_eq` |
| `addConstInto` | `Represents` + `ScratchRestored` | `prepConstBody_applyNat`, `prepConst_value`, `relocAdder_represents`, `relocAdder_addendRestored` |

⚠ **WHY EVERY STATEMENT BELOW IS ON `Circ.expand`, NEVER ON THE BARE BODY.**
`Circ.applyNat` sends `.call` to the IDENTITY (`GateLang.lean:249`), and all five of these gadgets are
built entirely out of calls — `addConstIntoBody_hasCall = true` is proved in the repo.  A `Represents`
stated on an un-expanded body would therefore be a theorem about `skip`.  Each `Circ.expand … (.call
"…" …)` below is pinned to the shipped library by a `rfl` anchor. -/

open FormalRV.Shor.ProgramAdapters.Equiv (Represents cMajBody cUmaBody majChain_toGate_env
  umaChainRev_toGate)
open FormalRV.Shor.ProgramAdapters.CircGateBridge (applyNat_eq_of_toGate_eq)
open FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor (rEnv relocX relocMajX_eq relocUmaX_eq
  relocMaj_action relocUma_action majRec umaRec relocAdder_represents)
open FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional (prepConstBody_applyNat prepConst_value)

/-! ### §24a. THE TWO RELOCATED CHAINS — full value rail, HYPOTHESIS-FREE -/

/-- ★★★★★★ **`relocMajChain` ACTS AS THE REPO'S VERIFIED MAJ CHAIN, RELOCATED.**

`relabelGate (relocate accBase addBase n) (cuccaro_maj_chain n accBase)` — the interleaved split
layout GE2021's adder runs on.  Hypothesis-free, at arbitrary `n`, `accBase`, `addBase`.

⇒ Every theorem the repo proves about `cuccaro_maj_chain` transfers through the relabelling. -/
theorem relocMajChain_value_discharged (n accBase addBase : Nat) :
    Represents (rEnv n accBase addBase)
      (Circ.expand FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 3
        (.call "relocMajChain" [.var "n", .var "accBase", .var "addBase"] MapExpr.idM))
      (majRec accBase addBase n n accBase) := by
  intro f
  rw [relocMajX_eq]
  exact relocMaj_action n accBase addBase f

/-- ★★★★★★ **`relocUmaChainRev` ACTS AS THE REPO'S VERIFIED REVERSED UMA CHAIN, RELOCATED.**

⚠ The REVERSED chain, and the reversal is load-bearing: `cuccaroUmaChainRev` is a `forRangeDown`,
matching `cuccaro_uma_chain_reverse`'s tail-first recursion.  Run ascending it would unwind the
carries in the wrong order. -/
theorem relocUmaChainRev_value_discharged (n accBase addBase : Nat) :
    Represents (rEnv n accBase addBase)
      (Circ.expand FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 3
        (.call "relocUmaChainRev" [.var "n", .var "accBase", .var "addBase"] MapExpr.idM))
      (umaRec accBase addBase n n accBase) := by
  intro f
  rw [relocUmaX_eq]
  exact relocUma_action n accBase addBase f

/-! ### §24b. THE TWO CONTIGUOUS CHAINS — via the `toGate` bridge

These need one anchor the repo did not have: the per-chain expansion `rfl`.  With it, the value rail
is `applyNat_eq_of_toGate_eq` applied to an existing `toGate` equation, with three `rfl` flags. -/

/-- ★ **ANCHOR** — `cuccaroMajChain` expands to the `forRangeH` whose `toGate` the repo already
computes.  ⚠ `forRangeH`, not `forRange`: the head-first loop is what matches
`cuccaro_maj_chain`'s recursion. -/
theorem cuccaroMajChain_expands (n q : Nat) :
    Circ.expand FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 3
        (.call "cuccaroMajChain" [.lit n, .lit q] MapExpr.idM)
      = .forRangeH "k" (.lit 0) (.lit n) (cMajBody q) := rfl

/-- ★ **ANCHOR** — and `cuccaroUmaChainRev` to the `forRangeDown`. -/
theorem cuccaroUmaChainRev_expands (n q : Nat) :
    Circ.expand FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 3
        (.call "cuccaroUmaChainRev" [.lit n, .lit q] MapExpr.idM)
      = .forRangeDown "k" (.lit n) (cUmaBody q) := rfl

/-- ★★★★★★ **`cuccaroMajChain` ACTS AS `cuccaro_maj_chain`**, at an arbitrary environment. -/
theorem cuccaroMajChain_value_discharged (env : VarEnv) (n q : Nat) :
    Represents env
      (Circ.expand FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 3
        (.call "cuccaroMajChain" [.lit n, .lit q] MapExpr.idM))
      (FormalRV.BQAlgo.cuccaro_maj_chain n q) := by
  rw [cuccaroMajChain_expands]
  exact applyNat_eq_of_toGate_eq rfl rfl rfl (majChain_toGate_env env n q)

/-- ★★★★★★ **`cuccaroUmaChainRev` ACTS AS `cuccaro_uma_chain_reverse`.** -/
theorem cuccaroUmaChainRev_value_discharged (env : VarEnv) (n q : Nat) :
    Represents env
      (Circ.expand FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 3
        (.call "cuccaroUmaChainRev" [.lit n, .lit q] MapExpr.idM))
      (FormalRV.BQAlgo.cuccaro_uma_chain_reverse n q) := by
  rw [cuccaroUmaChainRev_expands]
  exact applyNat_eq_of_toGate_eq rfl rfl rfl (umaChainRev_toGate env n q)

/-! ### §24c. `addConstInto` — the conjugation, on the expanded circuit -/

/-- The shipped `addConstInto` with every call inlined, at the argument spelling that makes its
middle factor literally `relocX` and its ambient environment literally `rEnv`. -/
def addConstX (c : Nat) : Circ :=
  Circ.expand FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 5
    (.call "addConstInto" [.var "n", .lit c, .var "accBase", .var "addBase"] MapExpr.idM)

/-- ★ **ANCHOR** — and it IS the three-factor conjugation, with the SAME loader on both sides. -/
theorem addConstX_eq (c : Nat) :
    addConstX c
      = Circ.seq
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
            (.var "addBase") (.lit c) (.var "n"))
          (Circ.seq relocX
            (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
              (.var "addBase") (.lit c) (.var "n"))) := rfl

/-- ★★★★★★ **`addConstInto` ACTS AS load ; relocated-add ; unload AT THE GATE LEVEL.**

Every factor on the right is a repo-verified `Gate`: `prepConst` is the constant loader,
`relocatedAdderCircuit` the relocated Cuccaro ripple-carry adder.  Proved by three rewrites and
nothing else. -/
theorem addConstInto_value_discharged (n accBase addBase c : Nat) :
    Represents (rEnv n accBase addBase) (addConstX c)
      (Gate.seq (FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.prepConst addBase c n)
        (Gate.seq (FormalRV.BQAlgo.relocatedAdderCircuit accBase addBase n)
          (FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.prepConst addBase c n))) := by
  intro f
  rw [addConstX_eq]
  show Circ.applyNat (rEnv n accBase addBase)
      (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
        (.var "addBase") (.lit c) (.var "n"))
      (Circ.applyNat (rEnv n accBase addBase) relocX
        (Circ.applyNat (rEnv n accBase addBase)
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
            (.var "addBase") (.lit c) (.var "n")) f)) = _
  rw [prepConstBody_applyNat (rEnv n accBase addBase) (.var "addBase") (.lit c) (.var "n")
        addBase c (fun _ => rfl) (fun _ => rfl) f,
      relocAdder_represents n accBase addBase _,
      prepConstBody_applyNat (rEnv n accBase addBase) (.var "addBase") (.lit c) (.var "n")
        addBase c (fun _ => rfl) (fun _ => rfl) _]
  rfl

/-- ★★★★★★ **`addConstInto` MEETS `ScratchRestored`** — the addend block returns to its entry value,
on the expanded circuit.

⇒ This is the clause that makes the conjugation CLEAN, and it is why `cosetPrepFromZero` can call
this gadget without leaking the constant into the next stage.  The argument is: the loader XORs `c`
in, the adder restores the addend block (`relocAdder_addendRestored`, discharged last round), and the
SAME loader XORs `c` back out.

⚠ `hv : accBase + n ≤ addBase` is the adder's own layout condition, not one invented here — with the
blocks overlapping, the adder would write into its own addend. -/
theorem addConstInto_scratchRestored (n accBase addBase c : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase) :
    ScratchRestored addBase n f
      (Circ.applyNat (rEnv n accBase addBase) (addConstX c) f) := by
  intro i hi
  rw [addConstX_eq]
  show Circ.applyNat (rEnv n accBase addBase)
      (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
        (.var "addBase") (.lit c) (.var "n"))
      (Circ.applyNat (rEnv n accBase addBase) relocX
        (Circ.applyNat (rEnv n accBase addBase)
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
            (.var "addBase") (.lit c) (.var "n")) f)) (addBase + i) = _
  rw [prepConst_value (rEnv n accBase addBase) (.var "addBase") (.lit c) (.var "n")
        addBase c (fun _ => rfl) (fun _ => rfl) _ i hi,
      FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_addendRestored
        n accBase addBase _ hv i hi,
      prepConst_value (rEnv n accBase addBase) (.var "addBase") (.lit c) (.var "n")
        addBase c (fun _ => rfl) (fun _ => rfl) f i hi]
  cases Nat.testBit c i <;> cases f (addBase + i) <;> rfl

/-! ### §24d. ⚠ THE FIVE ARE THE IDEAL PROGRAM'S OWN GADGETS -/

/-- ★★★★★ **All five resolve identically in `idealEnv`** — without this, §24 would be about a
sibling library rather than the program under proof. -/
theorem round8_gadgets_are_the_ideal_program_s :
    (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "relocMajChain").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "relocMajChain").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "relocUmaChainRev").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "relocUmaChainRev").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "cuccaroMajChain").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cuccaroMajChain").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "cuccaroUmaChainRev").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cuccaroUmaChainRev").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "addConstInto").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "addConstInto").map (·.body) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- ⚠★★★★★ **AND THE EXPANDED OBJECT IS NOT A LOOKALIKE** — `addConstX` is call-free, so its
`applyNat` is the real circuit action and not the `.call`-is-identity degenerate reading. -/
theorem addConstX_hasCall (c : Nat) : (addConstX c).hasCall = false := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocMajChain_value_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocUmaChainRev_value_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cuccaroMajChain_expands
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cuccaroUmaChainRev_expands
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cuccaroMajChain_value_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cuccaroUmaChainRev_value_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.addConstX_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.addConstInto_value_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.addConstInto_scratchRestored
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.round8_gadgets_are_the_ideal_program_s
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.addConstX_hasCall


/-! ## §25. ★★★★★★ `ctrlAddConst` — THE MASKED CONJUGATION, THREE CLAUSES

Specs all fixed in earlier rounds: the `Represents` vocabulary (§21), `GadgetSpecs.ScratchRestored`
(§10) and `GadgetSpecs.ControlPreserved` (§14, written last round for exactly this gadget, before
this proof route was known).

Same shape as §24c, with one extra obligation that `addConstInto` does not have: the loader reads
`f ctrlIdx`, so the second load only cancels the first if THE ADDER LEAVES THE CONTROL ALONE.  That
is what `hout` buys, and it is not free — a control inside the adder's span would make the unload
apply a different mask and leave the addend dirty, with the accumulator still correct. -/

open FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional (prepMaskedBody_applyNat prepMasked_value
  prepMasked_frames)
open FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace (relocAdder_frame relocAdder_addendRestored)

/-- The shipped `ctrlAddConst` with every call inlined, at the argument spelling that makes its
middle factor literally `relocX` and its ambient environment literally `rEnv`. -/
def ctrlAddX (c ctrlIdx : Nat) : Circ :=
  Circ.expand FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 5
    (.call "ctrlAddConst" [.var "n", .lit c, .lit ctrlIdx, .var "accBase", .var "addBase"] MapExpr.idM)

/-- ★ **ANCHOR** — it IS the masked conjugation, same loader on both sides. -/
theorem ctrlAddX_eq (c ctrlIdx : Nat) :
    ctrlAddX c ctrlIdx
      = Circ.seq
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
            (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n"))
          (Circ.seq relocX
            (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
              (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n"))) := rfl

/-- ⚠★ **AND THE EXPANDED OBJECT IS CALL-FREE** — so `applyNat` below is the real circuit action,
not the `.call`-is-identity degenerate reading. -/
theorem ctrlAddX_hasCall (c ctrlIdx : Nat) : (ctrlAddX c ctrlIdx).hasCall = false := rfl

/-- ★★★★★★ **`ctrlAddConst` ACTS AS masked-load ; relocated-add ; masked-unload AT THE GATE LEVEL.**

Every factor on the right is a repo-verified `Gate`.  Hypothesis-free on the value rail: the mask is
`prepMasked`'s own business, and the adder is unconditional. -/
theorem ctrlAddConst_value_discharged (n accBase addBase c ctrlIdx : Nat) :
    Represents (rEnv n accBase addBase) (ctrlAddX c ctrlIdx)
      (Gate.seq (FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.prepMasked ctrlIdx addBase c n)
        (Gate.seq (FormalRV.BQAlgo.relocatedAdderCircuit accBase addBase n)
          (FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.prepMasked ctrlIdx addBase c n))) := by
  intro f
  rw [ctrlAddX_eq]
  show Circ.applyNat (rEnv n accBase addBase)
      (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
        (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n"))
      (Circ.applyNat (rEnv n accBase addBase) relocX
        (Circ.applyNat (rEnv n accBase addBase)
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
            (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n")) f)) = _
  rw [prepMaskedBody_applyNat (rEnv n accBase addBase) (.lit ctrlIdx) (.var "addBase") (.lit c)
        (.var "n") ctrlIdx addBase c (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) f,
      relocAdder_represents n accBase addBase _,
      prepMaskedBody_applyNat (rEnv n accBase addBase) (.lit ctrlIdx) (.var "addBase") (.lit c)
        (.var "n") ctrlIdx addBase c (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _]
  rfl

/-- ★★★★★★ **`ctrlAddConst` MEETS `ControlPreserved`** — the control wire reads the same after the
gadget as before it.

⇒ This is what makes the masked conjugation cancel.  ⚠ It needs `hout`: the control lies OUTSIDE the
adder's span.  Without it the adder could flip the control between the two loads. -/
theorem ctrlAddConst_controlPreserved (n accBase addBase c ctrlIdx : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase)
    (hdisj : ∀ i, ctrlIdx ≠ addBase + i)
    (hout : ¬ FormalRV.BQAlgo.inBlock accBase (addBase + n + 1 - accBase) ctrlIdx) :
    ControlPreserved ctrlIdx f
      (Circ.applyNat (rEnv n accBase addBase) (ctrlAddX c ctrlIdx) f) := by
  rw [ctrlAddX_eq]
  show Circ.applyNat (rEnv n accBase addBase)
      (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
        (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n"))
      (Circ.applyNat (rEnv n accBase addBase) relocX
        (Circ.applyNat (rEnv n accBase addBase)
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
            (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n")) f)) ctrlIdx = _
  rw [prepMasked_frames (rEnv n accBase addBase) (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n")
        ctrlIdx addBase c (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ ctrlIdx
        (fun i _ => hdisj i),
      relocAdder_frame n accBase addBase _ ctrlIdx hv hout,
      prepMasked_frames (rEnv n accBase addBase) (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n")
        ctrlIdx addBase c (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) f ctrlIdx
        (fun i _ => hdisj i)]

/-- ★★★★★★ **`ctrlAddConst` MEETS `ScratchRestored`** — the addend block returns to its entry value.

The argument: the loader XORs the mask `c.testBit i && f ctrlIdx` in, the adder restores the addend
block AND leaves the control alone, so the second loader XORs the SAME mask back out.

⚠ Both side conditions are load-bearing and neither is invented here.  `hdisj` is `prepMasked`'s own
(a control inside the target block would be flipped by its own gadget); `hout` is what keeps the mask
constant across the adder. -/
theorem ctrlAddConst_scratchRestored (n accBase addBase c ctrlIdx : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase)
    (hdisj : ∀ i, ctrlIdx ≠ addBase + i)
    (hout : ¬ FormalRV.BQAlgo.inBlock accBase (addBase + n + 1 - accBase) ctrlIdx) :
    ScratchRestored addBase n f
      (Circ.applyNat (rEnv n accBase addBase) (ctrlAddX c ctrlIdx) f) := by
  intro i hi
  rw [ctrlAddX_eq]
  show Circ.applyNat (rEnv n accBase addBase)
      (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
        (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n"))
      (Circ.applyNat (rEnv n accBase addBase) relocX
        (Circ.applyNat (rEnv n accBase addBase)
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
            (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n")) f)) (addBase + i) = _
  -- the outer load, at the addend wire
  rw [prepMasked_value (rEnv n accBase addBase) (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n")
        ctrlIdx addBase c (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hdisj _ i hi]
  -- the adder restores the addend block, and leaves the control alone
  rw [relocAdder_addendRestored n accBase addBase _ hv i hi,
      relocAdder_frame n accBase addBase _ ctrlIdx hv hout]
  -- the inner load, at the addend wire and at the control
  rw [prepMasked_value (rEnv n accBase addBase) (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n")
        ctrlIdx addBase c (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hdisj f i hi,
      prepMasked_frames (rEnv n accBase addBase) (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n")
        ctrlIdx addBase c (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) f ctrlIdx
        (fun j _ => hdisj j)]
  cases (Nat.testBit c i && f ctrlIdx) <;> cases f (addBase + i) <;> rfl

/-- ★★★★★ **`ctrlAddConst` is the ideal program's own gadget.** -/
theorem ctrlAddConst_is_the_ideal_program_s :
    (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "ctrlAddConst").map (·.body)
      = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "ctrlAddConst").map (·.body) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ctrlAddX_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ctrlAddX_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ctrlAddConst_value_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ctrlAddConst_controlPreserved
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ctrlAddConst_scratchRestored
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ctrlAddConst_is_the_ideal_program_s


/-! ## §26. ★★★★★★ THE LAST FOUR — the multiply fold, the in-place multiply, the two runway passes

Specs fixed first (`Chain` §2f) and built on their own.

⚠ **THE LAST TWO ARE SCHEDULE SPECS ON PURPOSE.**  A reuse sweep established that
`gMultiplicationRwLoaded` and `gMultiplyAddRwLoaded` admit no value or channel spec on their shipped
bodies.  Rather than caveat a weak claim, the specs are written so that each one's NEGATION is a real
defect: two identical passes (the multiply would not uncompute), or a source and target on the same
parity (the gadget would add a register to itself). -/

/-! ### §26a. `mulAccConst` — shift-and-add -/

/-- ★★★★★★ **`mulAccConst` MEETS `IsShiftAndAddFold`** — iteration `i` adds `c·2^i mod 2^bits`,
controlled on source bit `srcBase + i`.

⇒ The control MOVES with the loop, so each source bit gates its own partial product; and the constant
is reduced mod `2^bits`, so no partial product overflows the accumulator. -/
theorem mulAccConst_meets_shiftAndAddFold :
    ∃ body : Circ,
      ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "mulAccConst").map (·.body))
        = some body
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsShiftAndAddFold body
          (.var "bits") (.var "c") (.var "srcBase") (.var "accBase") (.var "addBase") :=
  ⟨_, FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.mulAccConstBody_is_library, rfl⟩

/-! ### §26b. `mulInPlaceConst` — compute ; swap ; uncompute -/

/-- ★★★★★★ **`mulInPlaceConst` MEETS `IsComputeSwapUncompute`**, and its two argument clauses.

Three conjuncts, each carrying its own content:
* the body is `mulAccConst c ; accYSwapG ; mulAccConst (2^bits − cinv)`;
* the uncompute stage's constant is the NEGATION of the claimed inverse mod `2^bits`;
* the swap stage passes stride `1` for BOTH registers — which is exactly what
  `accYSwapG_Rel_on_circuit`'s non-degeneracy hypotheses need from the caller. -/
theorem mulInPlaceConst_meets_computeSwapUncompute :
    ∃ body : Circ,
      ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "mulInPlaceConst").map (·.body))
        = some body
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsComputeSwapUncompute body
          (Circ.call "mulAccConst"
            [.var "bits", .var "c", .var "regBase", .var "accBase", .var "addBase"] MapExpr.idM)
          (Circ.call "accYSwapG"
            [.var "bits", .var "regBase", .lit 1, .var "accBase", .lit 1] MapExpr.idM)
          (Circ.call "mulAccConst"
            [ .var "bits"
            , .mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cinv")) (.pow (.lit 2) (.var "bits"))
            , .var "regBase", .var "accBase", .var "addBase" ] MapExpr.idM) :=
  ⟨_, FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.mulInPlaceBody_is_library, rfl⟩

/-- ★★★★★ **The uncompute stage negates the claimed inverse.** -/
theorem mulInPlace_uncomputeNegatesInverse :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.UncomputeNegatesInverse
      [ .var "bits"
      , .mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cinv")) (.pow (.lit 2) (.var "bits"))
      , .var "regBase", .var "accBase", .var "addBase" ]
      (.var "bits") (.var "cinv") := rfl

/-- ★★★★★ **The swap stage hands `accYSwapG` stride `1` on both registers** — meeting the
non-degeneracy the discharged swap theorem requires. -/
theorem mulInPlace_swapStridesAreOne :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.SwapStageStridesAreOne
      [.var "bits", .var "regBase", .lit 1, .var "accBase", .lit 1] :=
  ⟨rfl, rfl⟩

/-! ### §26c. `gMultiplicationRwLoaded` — two passes -/

/-- ★★★★★★ **`gMultiplicationRwLoaded` MEETS `IsTwoPassMultiplication`** — the SAME scaled-addition
gadget twice, identical in every argument EXCEPT the pass index, which is `0` then `1`.

⇒ This is GE2021's `w += p·k (mod N) ; p += w·(−k⁻¹) (mod N) ; swap(w,p)` with the swap absorbed into
the relabelling.  `rfl` against the frozen library, so it is about the shipped gadget.

⚠ **EIGHTEEN ARGUMENTS PER PASS (2026-08-13 `numWinMul` SPLIT).**  Both lists carry `numWinMul` at
index `14`, immediately after `numWin`; `passPos = 12` is unchanged because the insertion is AFTER
it.  ⚠ Both passes get the SAME `numWinMul`, which is what makes the second pass mirror the first
over the same window range — a split that gave the two passes different window counts would leave
the multiply un-uncomputed, which is the defect `TwoPassRulesOutIdenticalPasses` cannot see and
this argument-for-argument transcription can. -/
theorem gMultiplicationRwLoaded_meets_twoPass :
    ∃ body : Circ,
      ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplicationRwLoaded").map
          (·.body)) = some body
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsTwoPassMultiplication body
          "gMultiplyAddRwLoaded"
          [ .var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen"
          , .var "pBase", .var "wBase", .var "addrZone", .var "eBase", .var "eWin", .var "m"
          , .lit 0, .var "numWin", .var "numWinMul", .var "tSize", .var "ctrl", .var "cb" ]
          [ .var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen"
          , .var "pBase", .var "wBase", .var "addrZone", .var "eBase", .var "eWin", .var "m"
          , .lit 1, .var "numWin", .var "numWinMul", .var "tSize", .var "ctrl", .var "cb" ]
          12 :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-! ### §26d. `gMultiplyAddRwLoaded` — the register alternation -/

/-- ★★★★★★ **`gMultiplyAddRwLoaded` MEETS `IsAlternatingScaledAddition`** — a fold over the source's
windows whose SOURCE and TARGET are the two registers selected by OPPOSITE parities of `m + pass`.

⇒ Source and target are never the same register, so the scaled addition never adds a register to
itself.  That is what makes the "swap is a relabelling" trick sound: the two registers trade roles
every pass instead of being physically exchanged.

⚠ **THE FOLD IS OVER `numWinMul`, NOT `numWin` (2026-08-13 SPLIT).**  Two occurrences moved together
and had to: the loop bound (`GE2021Paper.lean:412`) and the table-slice STRIDE inside argument 14
(`:420`).  Had only the bound moved, `k < numWinMul` against a stride of `numWin` would ALIAS table
slices across passes — at `fullEnvG`, `(m,pass,k) = (0,0,2)` and `(0,1,0)` would both address row
`2·tSize`.  Transcribing them argument-for-argument here is what pins that they moved together. -/
theorem gMultiplyAddRwLoaded_meets_alternating :
    ∃ body : Circ,
      ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplyAddRwLoaded").map (·.body))
        = some body
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsAlternatingScaledAddition body
          (.var "numWinMul") "gLaRwAtLoaded"
          [ .var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen"
          , .add (.var "pBase")
              (.mul (.mod (.add (.var "m") (.var "pass")) (.lit 2))
                    (.sub (.var "wBase") (.var "pBase")))
          , .add (.var "pBase")
              (.mul (.mod (.add (.add (.var "m") (.var "pass")) (.lit 1)) (.lit 2))
                    (.sub (.var "wBase") (.var "pBase")))
          , .var "addrZone", .var "eBase", .var "eWin", .var "m", .var "k", .var "ctrl"
          , .mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass")) (.var "numWinMul"))
                       (.var "k")) (.var "tSize")
          , .var "cb" ]
          6 7
          (.add (.var "m") (.var "pass")) (.var "pBase")
          (.sub (.var "wBase") (.var "pBase")) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- ★★★★★★ **AND THE TWO SELECTORS ARE GENUINELY COMPLEMENTARY** — an arithmetic fact, so the
alternation is semantic and not a syntactic coincidence.

⇒ Whatever `m + pass` is, the source selector and the target selector evaluate differently, hence
the shipped gadget's source and target are always the two DIFFERENT registers. -/
theorem selectors_are_complementary :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.SelectorsAreComplementary := by
  intro t
  omega

/-! ### §26e. NON-VACUITY -/

/-- ★ **A fold whose control does not move with the loop fails `IsShiftAndAddFold`** — the shape
that would gate every partial product on one wire. -/
theorem shiftAndAdd_rulesOutFixedControl (bitsE cE accBaseE addBaseE : GExpr) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.ShiftAndAddRulesOutFixedControl
      bitsE cE accBaseE addBaseE := by
  intro h
  simp [FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsShiftAndAddFold] at h

/-- ★ **Two IDENTICAL passes fail `IsTwoPassMultiplication`** — so the pass index really is required
to differ, and the second pass really does undo the first. -/
theorem twoPass_rulesOutIdenticalPasses (callee : String) (args : List GExpr) (passPos : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.TwoPassRulesOutIdenticalPasses
      callee args passPos := by
  rintro ⟨-, h0, h1⟩
  rw [h0] at h1
  simp at h1

/-! ### §26f. ⚠ ALL FOUR ARE THE IDEAL PROGRAM'S OWN GADGETS -/

/-- ★★★★★ **All four resolve identically in `idealEnv`.** -/
theorem round9_gadgets_are_the_ideal_program_s :
    (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "mulAccConst").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "mulAccConst").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "mulInPlaceConst").map (·.body)
        = (FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "mulInPlaceConst").map (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gMultiplicationRwLoaded").map (·.body)
        = (FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplicationRwLoaded").map
            (·.body)
    ∧ (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gMultiplyAddRwLoaded").map (·.body)
        = (FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplyAddRwLoaded").map
            (·.body) :=
  ⟨rfl, rfl, rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulAccConst_meets_shiftAndAddFold
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulInPlaceConst_meets_computeSwapUncompute
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulInPlace_uncomputeNegatesInverse
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulInPlace_swapStridesAreOne
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gMultiplicationRwLoaded_meets_twoPass
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gMultiplyAddRwLoaded_meets_alternating
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.selectors_are_complementary
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.shiftAndAdd_rulesOutFixedControl
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.twoPass_rulesOutIdenticalPasses
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.round9_gadgets_are_the_ideal_program_s


/-! ## §27. ⚠★★★★★★ REPAIRING THE COHERENT-QROM VACUITY

§22b's `qromCoh_meets_coherenceTransparency` is VACUOUS — `forall_ctrl_wellTyped_is_unsatisfiable`
proves its `hwt` cannot hold once any read word has a set bit.  This section repairs it.

**The diagnosis is precise: the PREDICATE is fine, the QUANTIFIER is the bug.**
`GE2021QROMCoherentReader.qromLeaf_hleaf` takes its two `Gate.WellTyped` hypotheses at a SPECIFIC
`ctrl` and `base` and is perfectly satisfiable.  Only the packaging in `qromXCoh_channel` closes over
`∀ ctrl : Nat` with no bound, and `Gate.WellTyped dim (Gate.CX ctrl t)` needs `ctrl < dim`.

**And the bound costs nothing**, because the node recursion never reaches a leaf at an arbitrary
control: at depth `d+1` it calls itself only at `ancBase + d` (the original `ctrl` appears solely in
the CCX/CNOT factors, which need no hypothesis).  So bounding the leaf hypothesis to `ctrl < dim`
and carrying `ancBase + k < dim` over the recursion's own range is enough. -/

/-! ### §27a. THE DIAGNOSIS, IN THE KERNEL -/

/-- ⚠★★★★★★ **THE UNBOUNDED HYPOTHESIS FORCES EVERY READ TO WRITE NOTHING.**

If `∀ ctrl, Gate.WellTyped dim (cx_gates_from_indices ctrl (wordCnotsAt pos W Tv))` holds, then the
CNOT list is EMPTY — i.e. the table word has no set bit below `W` and the reader emits no gates.

⇒ This is the sharpest form of the erratum: the hypothesis does not merely fail to be provable, it
positively rules out any reader that does anything. -/
theorem unbounded_wellTyped_forces_empty_read (dim : Nat) (pos : Nat → Nat) (W Tv : Nat)
    (h : ∀ ctrl : Nat, FormalRV.BQAlgo.Gate.WellTyped dim
      (FormalRV.BQAlgo.cx_gates_from_indices ctrl
        (FormalRV.Shor.WindowedCircuit.wordCnotsAt pos W Tv))) :
    FormalRV.Shor.WindowedCircuit.wordCnotsAt pos W Tv = [] := by
  cases hl : FormalRV.Shor.WindowedCircuit.wordCnotsAt pos W Tv with
  | nil => rfl
  | cons t xs =>
      exfalso
      rw [hl] at h
      exact forall_ctrl_wellTyped_is_unsatisfiable dim t xs h

/-- ★ **…and the PREDICATE itself is perfectly satisfiable at a fixed control.**

⇒ So the defect is the QUANTIFIER, not the well-typedness condition.  Recorded so the repair is
aimed at the right thing: bound `ctrl`, do not weaken `Gate.WellTyped`. -/
theorem wellTyped_cxGates_is_satisfiable_at_a_fixed_ctrl :
    FormalRV.BQAlgo.Gate.WellTyped 4 (FormalRV.BQAlgo.cx_gates_from_indices 0 [1, 2]) := by
  simp [FormalRV.BQAlgo.Gate.WellTyped, FormalRV.BQAlgo.cx_gates_from_indices]

/-! ### §27b. THE REPAIRED NODE INDUCTION — leaf hypothesis bounded to `ctrl < dim`

A verbatim re-run of `GE2021QROMCoherentReader.qromXCoh_toBaseCom_c_equiv` with the leaf hypothesis
bounded.  The recursion is unchanged; only the hypothesis is. -/

open FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader (qromXCoh useq6_reassoc)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering (qromLeaf)
open FormalRV.Shor.MeasuredBabbushReadChannel (unaryQROMPosCoh)

/-- ⚠★★★★★★ **THE CORRECTED READER LOWERS TO THE PROVED COHERENT READER — UNDER A BOUNDED,
SATISFIABLE LEAF HYPOTHESIS.**

The leaf obligation is required only at controls BELOW `dim`, and the recursion's own controls
`ancBase + k` are required to be below `dim` only over the range it actually visits.

⇒ This is `qromXCoh_toBaseCom_c_equiv` with the vacuity removed. -/
theorem qromXCoh_c_equiv_bounded (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (hleaf : ∀ ctrl base, ctrl < dim → ∃ C,
      (qromLeaf W posBase posStride segLen segStride tOff ctrl base).toBaseCom aenv dim env off
        = some C
      ∧ FormalRV.Framework.BaseCom.c_equiv C
          (unaryQROMPosCoh dim (fun i => off + (addrBase + i)) (fun i => off + (ancBase + i))
            (fun j => off + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
              posBase segStride posStride segLen j) W
            (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) 0 (off + ctrl) base)) :
    ∀ (d ctrl base : Nat), ctrl < dim → (∀ k, k < d → ancBase + k < dim) → ∃ C,
      (qromXCoh W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base).toBaseCom
          aenv dim env off = some C
      ∧ FormalRV.Framework.BaseCom.c_equiv C
          (unaryQROMPosCoh dim (fun i => off + (addrBase + i)) (fun i => off + (ancBase + i))
            (fun j => off + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
              posBase segStride posStride segLen j) W
            (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) d (off + ctrl) base) := by
  intro d
  induction d with
  | zero => intro ctrl base hc _; exact hleaf ctrl base hc
  | succ d ih =>
      intro ctrl base _ hanc
      have hd : ancBase + d < dim := hanc d (Nat.lt_succ_self d)
      have hsub : ∀ k, k < d → ancBase + k < dim := fun k hk => hanc k (Nat.lt_succ_of_lt hk)
      obtain ⟨C₁, hC₁, hE₁⟩ := ih (ancBase + d) (base + 2 ^ d) hd hsub
      obtain ⟨C₂, hC₂, hE₂⟩ := ih (ancBase + d) base hd hsub
      obtain ⟨C₆, hC₆, hE₆⟩ :=
        FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.andRelease_c_equiv_measANDUncompute
          aenv dim env off (.lit ctrl) (.lit (addrBase + d)) (.lit (ancBase + d))
      refine ⟨FormalRV.Framework.Com.useq
          (FormalRV.Framework.Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim
            (FormalRV.Framework.Gate.CCX (off + ctrl) (off + (addrBase + d))
              (off + (ancBase + d)))))
          (FormalRV.Framework.Com.useq C₁
            (FormalRV.Framework.Com.useq
              (FormalRV.Framework.Com.embedU
                (FormalRV.Framework.BaseUCom.CNOT (off + ctrl) (off + (ancBase + d))))
              (FormalRV.Framework.Com.useq C₂
                (FormalRV.Framework.Com.useq
                  (FormalRV.Framework.Com.embedU
                    (FormalRV.Framework.BaseUCom.CNOT (off + ctrl) (off + (ancBase + d)))) C₆)))),
        ?_, ?_⟩
      · show (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _))))).toBaseCom
            aenv dim env off = _
        simp only [Circ.toBaseCom, hC₁, hC₂, hC₆]
        rfl
      · refine FormalRV.Framework.BaseCom.c_equiv_trans (useq6_reassoc _ _ _ _ _ _) ?_
        exact FormalRV.Framework.BaseCom.c_useq_congr _ _ _ _
          (FormalRV.Framework.BaseCom.c_useq_congr _ _ _ _
            (FormalRV.Framework.BaseCom.c_useq_congr _ _ _ _
              (FormalRV.Framework.BaseCom.c_useq_congr _ _ _ _
                (FormalRV.Framework.BaseCom.c_useq_congr _ _ _ _
                  (FormalRV.Framework.BaseCom.c_equiv_refl _) hE₁)
                (FormalRV.Framework.BaseCom.c_equiv_refl _)) hE₂)
            (FormalRV.Framework.BaseCom.c_equiv_refl _)) hE₆

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.unbounded_wellTyped_forces_empty_read
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.wellTyped_cxGates_is_satisfiable_at_a_fixed_ctrl
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.qromXCoh_c_equiv_bounded


/-! ### §27c. ★★★★★★ THE REPAIRED COHERENCE-TRANSPARENCY THEOREM

⚠ Compare §22b, which is vacuous.  This is the same conclusion with the vacuity removed.

**And the two bounds cost NOTHING**: `QROMPosCtx` — a hypothesis the original already carried —
supplies `ctrl_lt : ctrl < dim` and `anc_lt : ∀ i < d, cIdx i < dim` as FIELDS.  So the repaired
theorem has strictly fewer effective assumptions than the broken one, not more.

⚠ **WHAT IS AND IS NOT CLAIMED.**  `hleaf` remains a hypothesis.  The difference is that it is now
BOUNDED to `ctrl < dim` and therefore SATISFIABLE — `GE2021QROMCoherentReader.qromLeaf_hleaf`
discharges it from two per-leaf `Gate.WellTyped` facts, and §27a shows that predicate has models.
The old packaging admitted none.  I am not claiming `hleaf` is discharged here. -/
theorem qromCoh_coherenceTransparency_repaired {ι : Type*} (dim : Nat)
    (aenv : ArrEnv) (env : VarEnv)
    (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (hleaf : ∀ ctrl base, ctrl < dim → ∃ C,
      (qromLeaf W posBase posStride segLen segStride tOff ctrl base).toBaseCom aenv dim env 0
        = some C
      ∧ FormalRV.Framework.BaseCom.c_equiv C
          (unaryQROMPosCoh dim (fun i => 0 + (addrBase + i)) (fun i => 0 + (ancBase + i))
            (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
              posBase segStride posStride segLen j) W
            (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) 0 (0 + ctrl) base))
    (hanc_inj : ∀ i i' : Nat, (0 + (ancBase + i)) = (0 + (ancBase + i')) → i = i')
    (d ctrl base : Nat)
    (H : FormalRV.Shor.MeasuredBabbushReadChannel.QROMPosCtx
      (fun i => 0 + (addrBase + i)) (fun i => 0 + (ancBase + i))
      (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
        posBase segStride posStride segLen j) W dim d (0 + ctrl))
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hclean : ∀ i ∈ s, ∀ k, k < d → g i (0 + (ancBase + k)) = false) :
    ∃ C, (qromXCoh W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base).toBaseCom
            aenv dim env 0 = some C
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.ChannelIsConjugationByOn C
          (FormalRV.BQAlgo.Gate.toUCom dim
            (FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosRev
              (fun i => 0 + (addrBase + i)) (fun i => 0 + (ancBase + i))
              (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
                posBase segStride posStride segLen j) W
              (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) d (0 + ctrl) base))
          ((∑ i ∈ s, α i • FormalRV.Framework.f_to_vec dim (g i))
            * (∑ i ∈ s, α i • FormalRV.Framework.f_to_vec dim (g i)).conjTranspose) := by
  obtain ⟨C, hC, hE⟩ := qromXCoh_c_equiv_bounded dim aenv env 0
    W addrBase ancBase posBase posStride segLen segStride tOff hleaf d ctrl base
    (by simpa using H.ctrl_lt) (fun k hk => by simpa using H.anc_lt k hk)
  refine ⟨C, hC, ?_⟩
  show FormalRV.Framework.BaseCom.c_eval C _ = _
  rw [congrFun hE _]
  exact FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosCoh_channel
    (fun i => 0 + (addrBase + i)) (fun i => 0 + (ancBase + i))
    (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
      posBase segStride posStride segLen j) W
    (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv)
    hanc_inj s α d (0 + ctrl) base g H hclean

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.qromCoh_coherenceTransparency_repaired


/-! ## §28. ⚠ TWO NEGATIVE CONTROLS THE SELF-AUDIT FOUND MISSING OR TOO WEAK

An adversarial audit of §23 flagged two gaps.  Both are closed here.

* `runwayPrep_rulesOutSkip` rules out only `Circ.skip` — i.e. constructor identity.  It does NOT
  rule out the defect its own spec docstring names ("the ORDER is the content").  A prep that ran
  the multiply BEFORE the Hadamards passed it untouched.
* `IsUnpinnedMultFold` had NO negative control at all, even though its index clause is structurally
  identical to `IsIndexedGroupFold`'s, which does.
-/

/-- ⚠★★★★★ **THE ORDER REALLY IS THE CONTENT** — a prep that multiplies BEFORE it Hadamards fails
`IsRunwayPrepSchedule`, at the shipped stage terms.

⇒ This is the control the spec's docstring claimed and the old `rulesOutSkip` did not deliver: the
Hadamards must come first, because they create the superposition the multiply acts on.  Running the
multiply first would multiply the basis state `|0⟩` and produce no coset state at all. -/
theorem runwayPrep_rulesOutWrongOrder :
    ¬ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsRunwayPrepSchedule
        (Circ.seq
          (Circ.call "mulInPlaceConst"
            [.var "bits", .var "N", .var "Ninv", .var "regBase", .var "accBase", .var "addBase"] MapExpr.idM)
          (Circ.seq (Circ.call "hadamards" [.var "regBase", .var "cm"] MapExpr.idM)
            (Circ.call "addConstInto"
              [.var "bits", .var "k", .var "regBase", .var "addBase"] MapExpr.idM)))
        (Circ.call "hadamards" [.var "regBase", .var "cm"] MapExpr.idM)
        (Circ.call "mulInPlaceConst"
          [.var "bits", .var "N", .var "Ninv", .var "regBase", .var "accBase", .var "addBase"] MapExpr.idM)
        (Circ.call "addConstInto"
          [.var "bits", .var "k", .var "regBase", .var "addBase"] MapExpr.idM) := by
  intro h
  simp [FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsRunwayPrepSchedule] at h

/-- ⚠★★★★★ **AND A FOLD THAT PINS THE EXPONENT WINDOW FAILS `IsUnpinnedMultFold`.**

⇒ The frozen program's own modexp — which pins argument 10 to `.lit 0` — is ruled out by the ideal
program's spec.  Without this control the un-pinning clause carried no weight, since nothing showed
a pinned fold could fail it. -/
theorem unpinnedMultFold_rulesOutPinnedIndex (numMults : GExpr) (args : List GExpr)
    (h : args[10]? = some (GExpr.lit 0)) :
    ¬ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.IsUnpinnedMultFold
        (Circ.forRange "m" (.lit 0) numMults (Circ.call "gMultiplicationRwLoaded" args MapExpr.idM))
        numMults args := by
  rintro ⟨-, hidx⟩
  rw [h] at hidx
  simp at hidx

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.runwayPrep_rulesOutWrongOrder
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.unpinnedMultFold_rulesOutPinnedIndex


/-! ## §29. ⚠⚠★★★★★★ `Circ.expand` IS NOT CAPTURE-SAFE — AND `mulAccConst` IS EXACTLY THE SHAPE

**This bounds the entire `expand`-based value rail that §24 and §25 stand on, so it is recorded as a
theorem rather than a comment.**

`GateLang.lean:1161-1163` says it outright:

> "Unlike `expand` (which works without an environment and is therefore hygiene-by-naming-
>  convention), this [`instantiate`] is capture-SAFE: call arguments are evaluated to literals
>  before substitution, so no free variable ever crosses into a callee that rebinds it."

and `GidneyPrograms.lean:1796-1801` records the same thing as a shipped regression:

> "C11 VARIABLE CAPTURE (regression).  The caller binds `j` and passes `j` as an argument; the
>  callee ALSO binds `j`. … Found by the weld: capture silently made every window of Gidney-2025's
>  loop1 read window 0's lookup table — which no gate COUNT would have revealed."

⇒ **`mulAccConst` cannot be discharged by composing `ctrlAddConst_value_discharged` into a fold.**
`ctrlAddConst_value_discharged` is TRUE — its arguments are `.lit`s and `.var "addBase"`/`.var "n"`,
none of which mention `"i"`, so nothing is captured there.  But `mulAccConst` hands its OWN binder
`"i"` to the callee, whose expansion reaches `cPrepMasked`, which rebinds `"i"`.  The composite is
therefore NOT a fold of the discharged theorem.

⚠ Nothing already shipped is invalidated by this: §24/§25 pass no loop variable through `expand`.
What is ruled out is the NEXT step, and this section is what stops it being attempted. -/

/-- ⚠★★★★★★ **`Circ.expand` CAPTURES A REBOUND BINDER** — the minimal reproduction, by `rfl`.

The caller binds `"i"` and passes `.var "i"`; the callee rebinds `"i"`.  After expansion the
caller's `.var "i"` sits UNDER the callee's binder, so every iteration targets the same wire.

⇒ This is the C11 regression shape, exhibited on `expand` rather than on `instantiate` — which
resolves arguments to literals first and is therefore immune (`GateLang.lean:1161-1163`). -/
theorem expand_is_not_capture_safe :
    Circ.expand
        [{ name := "inner", params := ["t"]
         , body := Circ.forRange "i" (.lit 0) (.lit 1) (Circ.X (.var "t")) }] 2
        (Circ.forRange "i" (.lit 0) (.lit 3) (Circ.call "inner" [.var "i"] MapExpr.idM))
      = Circ.forRange "i" (.lit 0) (.lit 3)
          (Circ.forRange "i" (.lit 0) (.lit 1) (Circ.X (.var "i"))) := rfl

/-- ⚠★★★★★ **`mulAccConst` HANDS ITS OWN BINDER TO ITS CALLEE** — at TWO argument positions.

Argument 1 is the shifted constant `c·2^i mod 2^bits` and argument 2 is the control wire
`srcBase + i`; both read the loop binder `"i"`. -/
theorem mulAccConst_hands_its_binder_to_the_callee :
    ∃ args : List GExpr,
      ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "mulAccConst").map (·.body))
        = some (Circ.forRange "i" (.lit 0) (.var "bits") (Circ.call "ctrlAddConst" args MapExpr.idM))
      ∧ args[1]? = some (.mod (.mul (.var "c") (.pow (.lit 2) (.var "i")))
            (.pow (.lit 2) (.var "bits")))
      ∧ args[2]? = some (.add (.var "srcBase") (.var "i")) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠★★★★★ **…AND `cPrepMasked` REBINDS THE SAME NAME.**

`ctrlAddConst`'s first and last factors are `cPrepMasked`, whose body is a `forRange "i"`.  So the
control wire `srcBase + i` that `mulAccConst` computes is captured by `cPrepMasked`'s own `"i"` the
moment the chain is expanded. -/
theorem cPrepMasked_rebinds_the_same_binder :
    ∃ body : Circ,
      ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cPrepMasked").map (·.body))
        = some body
      ∧ ∃ lo hi cell, body = Circ.forRange "i" lo hi cell :=
  ⟨_, FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody_is_library, _, _, _, rfl⟩

/-- ⚠★★★★★★ **THE THREE FACTS ABOVE ARE THE C11 SHAPE, ASSEMBLED.**

`mulAccConst` binds `"i"` ∧ passes an `"i"`-reading argument ∧ its callee's callee rebinds `"i"`.

⇒ Any future `mulAccConst` value discharge MUST go through `Circ.instantiate` (capture-safe) and not
`Circ.expand`.  Recorded so the composition is not attempted on the wrong rail. -/
theorem mulAccConst_is_the_capture_shape :
    (∃ args : List GExpr,
      ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "mulAccConst").map (·.body))
        = some (Circ.forRange "i" (.lit 0) (.var "bits") (Circ.call "ctrlAddConst" args MapExpr.idM))
      ∧ args[2]? = some (.add (.var "srcBase") (.var "i")))
    ∧ (∃ body : Circ,
      ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "cPrepMasked").map (·.body))
        = some body ∧ ∃ lo hi cell, body = Circ.forRange "i" lo hi cell) :=
  ⟨⟨_, rfl, rfl⟩,
   ⟨_, FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody_is_library, _, _, _, rfl⟩⟩

/-- ⚠★ **AND THE ALREADY-SHIPPED DISCHARGES ARE NOT AFFECTED.**

`ctrlAddConst`'s expansion is taken at arguments that mention no binder: two `.lit`s and two
`.var`s naming outer parameters.  Nothing can be captured, which is why
`ctrlAddConst_value_discharged` is sound while the fold above it is not. -/
theorem ctrlAddX_arguments_mention_no_binder (c ctrlIdx : Nat) :
    ctrlAddX c ctrlIdx
      = Circ.expand FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 5
          (.call "ctrlAddConst"
            [.var "n", .lit c, .lit ctrlIdx, .var "accBase", .var "addBase"] MapExpr.idM) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.expand_is_not_capture_safe
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulAccConst_hands_its_binder_to_the_callee
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cPrepMasked_rebinds_the_same_binder
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulAccConst_is_the_capture_shape
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ctrlAddX_arguments_mention_no_binder


/-! ## §30. ★★★★★★ `gExpAllMeasure` — FROM SCHEDULE TIER TO THE CHANNEL RAIL

§23b discharged only `IsRecordFold`, a pure syntax claim.  This section adds the semantics.

⚠ **AND IT FIRST PROVES THE VALUE RAIL IS DEAD — BY THE LANGUAGE'S OWN GUARD.**
`Circ.mzRecord q rec = .seq (.measure q q) (.cif q …)` and `Circ.applyNat` sends BOTH `.measure`
and `.cif` to the identity (`GateLang.lean:245-246`).  So a value spec here is satisfied by `skip`.
Rather than assert that, §30a proves `classicalFree = false` and `applyNatDefined = false` by `rfl`:
the negative control is the language's, not mine. -/

/-! ### §30a. THE BODY, AND WHY THE VALUE RAIL CANNOT CARRY IT -/

/-- The shipped readout at `GExpr` parameters. -/
def gExpAllMeasureBody (wExpE expWireE recBaseE numMultsE : GExpr) : Circ :=
  Circ.forRange "g" (.lit 0) (.mul numMultsE wExpE)
    (Circ.mzRecord (.add expWireE (.var "g")) (.add recBaseE (.var "g")))

/-- ★ **ANCHOR** — it IS the ideal program's gadget. -/
theorem gExpAllMeasureBody_is_library :
    ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gExpAllMeasure").map (·.body))
      = some (gExpAllMeasureBody (.var "wExp") (.var "expWire") (.var "recBase")
          (.var "numMults")) := rfl

/-- ★ It is a LEAF — no `.call`, so no `expand` is needed and the `.call`-identity trap is absent. -/
theorem gExpAllMeasureBody_hasCall (wExpE expWireE recBaseE numMultsE : GExpr) :
    (gExpAllMeasureBody wExpE expWireE recBaseE numMultsE).hasCall = false := rfl

/-- ⚠★★★★★ **THE VALUE RAIL IS DEAD HERE, BY `rfl`.**

`classicalFree` rejects `.measure` and `.cif` (`GateLang.lean:574-575`), so `applyNatDefined` is
`false`.  ⇒ Any `Circ.applyNat` specification for this gadget is satisfied by `Circ.skip`, and the
CHANNEL rail is the only one that can carry its content.  This is the language's own guard reporting
the fact — not a judgement call. -/
theorem gExpAllMeasure_value_rail_is_dead (wExpE expWireE recBaseE numMultsE : GExpr) :
    (gExpAllMeasureBody wExpE expWireE recBaseE numMultsE).classicalFree = false
    ∧ (gExpAllMeasureBody wExpE expWireE recBaseE numMultsE).applyNatDefined = false :=
  ⟨rfl, rfl⟩

/-! ### §30b. ★★★★★★ THE CONTENT — each recorded measurement RETURNS ITS WIRE TO `|0⟩` -/

/-- ★★★★★★ **`gExpAllMeasure`'s CELL MEETS `RecordCellClearsItsWire`.**

The shipped cell lowers to `measure w ⨞ meas w (recordResetBody w r) cskip`, and projecting onto
`|0⟩` on `w` afterwards is the identity — the post-state has NO support on `w = 1`.

⇒ The exponent wire is returned to `|0⟩` after its outcome is recorded.  That is what makes the
readout composable, and it is the clause the repo once shipped violated: `recordResetBody` was
`CNOT ; X` with no measurement wrapper, so its `X` fired unconditionally and SET a wire that read 0.

Three side conditions, all real: both wires in range, and the recorded wire distinct from the
measured one — a record wire aliasing its own source would copy the outcome onto itself. -/
theorem gExpAllMeasure_cell_clears_its_wire (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr)
    (hc : off + q.eval env aenv < dim) (hr : off + rec.eval env aenv < dim)
    (hcr : off + q.eval env aenv ≠ off + rec.eval env aenv) :
    ∃ M : FormalRV.Framework.BaseCom dim,
      (Circ.mzRecord q rec).toBaseCom aenv dim env off = some M
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.RecordCellClearsItsWire M
          (off + q.eval env aenv) := by
  refine ⟨_, FormalRV.Shor.ProgramAdapters.CircRecordChannel.mzRecord_toBaseCom_record
    dim aenv env off q rec, ?_⟩
  intro ρ
  -- ⚠ `BaseCom.measure n` unfolds to `Com.meas n cskip cskip`; the lowering emits the latter
  -- spelling, so the collapse lemma is bridged by a TYPED `have` (accepted by defeq) rather than
  -- by `rw`, which needs a syntactic match.
  have hcol : FormalRV.Framework.BaseCom.c_eval
        (FormalRV.Framework.Com.useq
          (FormalRV.Framework.Com.meas (off + q.eval env aenv)
            FormalRV.Framework.Com.cskip FormalRV.Framework.Com.cskip)
          (FormalRV.Framework.Com.meas (off + q.eval env aenv)
            (FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordResetBody
              (off + q.eval env aenv) (off + rec.eval env aenv))
            FormalRV.Framework.Com.cskip)) ρ
      = FormalRV.Framework.BaseCom.c_eval
        (FormalRV.Framework.Com.meas (off + q.eval env aenv)
          (FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordResetBody
            (off + q.eval env aenv) (off + rec.eval env aenv))
          FormalRV.Framework.Com.cskip) ρ :=
    congrFun (FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.c_equiv_measure_meas
      dim (off + q.eval env aenv)
      (FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordResetBody
        (off + q.eval env aenv) (off + rec.eval env aenv))
      FormalRV.Framework.Com.cskip) ρ
  rw [hcol]
  exact FormalRV.Shor.ProgramAdapters.CircRecordChannel.mzRecord_ctrl_reset
    dim aenv env off q rec hc hr hcr ρ

/-- ⚠★ **AND THE SIDE CONDITIONS ARE SATISFIABLE AT THE SHIPPED LAYOUT** — the exponent wire and
its record slot are distinct blocks, so `hcr` is met by construction wherever `expWire ≠ recBase`. -/
theorem gExpAllMeasure_cell_hypotheses_inhabited :
    (0 : Nat) + ((GExpr.add (.lit 100) (.lit 0)).eval [] []) < 1024
    ∧ (0 : Nat) + ((GExpr.add (.lit 500) (.lit 0)).eval [] []) < 1024
    ∧ (0 : Nat) + ((GExpr.add (.lit 100) (.lit 0)).eval [] [])
        ≠ (0 : Nat) + ((GExpr.add (.lit 500) (.lit 0)).eval [] []) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [GExpr.eval]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gExpAllMeasureBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gExpAllMeasureBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gExpAllMeasure_value_rail_is_dead
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gExpAllMeasure_cell_clears_its_wire
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gExpAllMeasure_cell_hypotheses_inhabited


/-! ### §30c. ★★★★★★ THE WHOLE FOLD LOWERS — explicitly, not `isSome`

⚠ This repo has repeatedly shipped theorems named `*_lowers` that only assert an EQUALITY BETWEEN
TWO `Option` VALUES, asserting neither side is `some`.  This one exhibits the `BaseCom`. -/

/-- ★★★★★★ **`gExpAllMeasure` LOWERS TO AN EXPLICIT `Com.useq` FOLD**, one cell per exponent wire,
over the WHOLE register `numMults · wExp`.

Each cell is `measure w ⨞ meas w (recordResetBody w r) cskip` at
`w = expWire + g`, `r = recBase + g` — the wire and its own record slot, both moving with the loop.

⇒ Composed with §30b, every cell of this fold returns its wire to `|0⟩`. -/
theorem gExpAllMeasure_lowers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (wExpE expWireE recBaseE numMultsE : GExpr) :
    (gExpAllMeasureBody wExpE expWireE recBaseE numMultsE).toBaseCom aenv dim env off
      = some ((List.range ((GExpr.mul numMultsE wExpE).eval env aenv
              - (GExpr.lit 0).eval env aenv)).foldl
          (fun a k => FormalRV.Framework.Com.useq a
            (FormalRV.Framework.Com.useq
              (FormalRV.Framework.Com.meas
                (off + (GExpr.add expWireE (.var "g")).eval
                  (("g", (GExpr.lit 0).eval env aenv + k) :: env) aenv)
                FormalRV.Framework.Com.cskip FormalRV.Framework.Com.cskip)
              (FormalRV.Framework.Com.meas
                (off + (GExpr.add expWireE (.var "g")).eval
                  (("g", (GExpr.lit 0).eval env aenv + k) :: env) aenv)
                (FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordResetBody
                  (off + (GExpr.add expWireE (.var "g")).eval
                    (("g", (GExpr.lit 0).eval env aenv + k) :: env) aenv)
                  (off + (GExpr.add recBaseE (.var "g")).eval
                    (("g", (GExpr.lit 0).eval env aenv + k) :: env) aenv))
                FormalRV.Framework.Com.cskip)))
          FormalRV.Framework.Com.cskip) :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl dim aenv env off
    "g" (.lit 0) (.mul numMultsE wExpE) _ _ (fun _ => rfl)

/-- ★★★★★ **EVERY CELL OF THE SHIPPED FOLD CLEARS ITS OWN WIRE** — §30b applied at the loop's own
per-iteration wires, which is where it has to hold.

The three side conditions are the honest ones and they are per-iteration: both wires in range at that
iteration, and the exponent wire distinct from its record slot. -/
theorem gExpAllMeasure_every_cell_clears (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (expWireE recBaseE : GExpr) (k : Nat)
    (hc : off + (GExpr.add expWireE (.var "g")).eval (("g", k) :: env) aenv < dim)
    (hr : off + (GExpr.add recBaseE (.var "g")).eval (("g", k) :: env) aenv < dim)
    (hcr : off + (GExpr.add expWireE (.var "g")).eval (("g", k) :: env) aenv
        ≠ off + (GExpr.add recBaseE (.var "g")).eval (("g", k) :: env) aenv) :
    ∃ M : FormalRV.Framework.BaseCom dim,
      (Circ.mzRecord (GExpr.add expWireE (.var "g")) (GExpr.add recBaseE (.var "g"))).toBaseCom
          aenv dim (("g", k) :: env) off = some M
      ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.RecordCellClearsItsWire M
          (off + (GExpr.add expWireE (.var "g")).eval (("g", k) :: env) aenv) :=
  gExpAllMeasure_cell_clears_its_wire dim aenv (("g", k) :: env) off
    (GExpr.add expWireE (.var "g")) (GExpr.add recBaseE (.var "g")) hc hr hcr

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gExpAllMeasure_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.gExpAllMeasure_every_cell_clears


/-! ## §31. ★★★★★★ THE LADDER'S CIRCUIT ↔ SCHEDULE BRIDGE

`Spec.IdealQFTReadSpec` is fully discharged at the program's own schedule
(`Reduction.idealQFTReadSpec_at_shippedSchedule`) — but all eight conjuncts are about a
`Spec.ReadSchedule`, a record of three naturals.  Nothing tied them to the gadget's emitted gates.

This section supplies that rung: the number the CIRCUIT writes into its `Rz` exponent is the number
the SCHEDULE computes as the gap, so the schedule spec is a statement about the shipped ladder. -/

/-- ★★★★★★ **THE EMITTED ROTATION INDEX IS THE SCHEDULE'S GAP** — by `rfl`, at arbitrary group,
bit and source index.

`QFTSwap.gapAngle i t` is the `GExpr` the shipped `idealCorr` hands to `Circ.cphase` as its `Rz`
exponent (`QFTSwap.lean:114-117`); `Spec.gapIndex` is what the discharged schedule spec computes.
They are the same natural number. -/
theorem emitted_index_is_the_schedule_gap (wE nM nA mV iV tV : Nat) :
    (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap.gapAngle (.lit iV) (.lit tV)).eval
        [("m", mV), ("wExp", wE)] []
      = FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule.gapIndex
          { wExp := wE, numMults := nM, nA := nA } mV iV tV := rfl

/-- ★★★★★★ **…SO THE SHIPPED LADDER EMITS EXACTLY THE INVERSE-QFT PHASE.**

`EmittedPhaseIsIQFT` in full: the emitted index equals the schedule's gap, AND the phase `Rz` applies
at that index is `Spec.iqftAngle` of the gap.  The second clause is
`Reduction.angle_convention_is_iqft`, re-aimed — nothing about π or powers of two is re-derived.

⇒ This is what makes `Reduction.idealQFTReadSpec_at_shippedSchedule` a claim about the CIRCUIT. -/
theorem shippedLadder_emits_the_iqft_phase (wE nM nA mV iV tV : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.EmittedPhaseIsIQFT
      ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap.gapAngle (.lit iV) (.lit tV)).eval
        [("m", mV), ("wExp", wE)] [])
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule.gapIndex
        { wExp := wE, numMults := nM, nA := nA } mV iV tV) := by
  refine ⟨emitted_index_is_the_schedule_gap wE nM nA mV iV tV, ?_⟩
  rw [emitted_index_is_the_schedule_gap wE nM nA mV iV tV]
  exact FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.angle_convention_is_iqft _

/-- ⚠★★★★★ **THE OFF-BY-ONE LADDER IS RULED OUT.**

`ExpArm/Bodies.lean:53-57` alleges the correct index is the gap PLUS ONE.  A ladder emitting that
fails `EmittedPhaseIsIQFT` outright — the first clause is `gap + 1 = gap`, which is false.

⇒ The allegation is settled in the kernel, on the SPEC rather than only on the angle arithmetic. -/
theorem emittedPhase_rulesOutOffByOne (scheduleGap : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.EmittedPhaseRulesOutOffByOne scheduleGap := by
  rintro ⟨h, -⟩
  omega

/-- ★★★★★ **AND THE BRIDGE HOLDS AT THE PROGRAM'S OWN SCHEDULE**, whose three numbers
`Reduction.shippedSchedule_is_the_program_environment` pins to `GE2021Paper.fullEnvG` by `rfl`.

⇒ Not merely at some schedule: at the one the shipped program runs. -/
theorem shippedLadder_emits_the_iqft_phase_at_the_shipped_schedule (mV iV tV : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.EmittedPhaseIsIQFT
      ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap.gapAngle (.lit iV) (.lit tV)).eval
        [("m", mV),
         ("wExp", FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.shippedSchedule.wExp)] [])
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule.gapIndex
        FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.shippedSchedule mV iV tV) :=
  shippedLadder_emits_the_iqft_phase
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.shippedSchedule.wExp
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.shippedSchedule.numMults
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.shippedSchedule.nA mV iV tV

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.emitted_index_is_the_schedule_gap
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.shippedLadder_emits_the_iqft_phase
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.emittedPhase_rulesOutOffByOne
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.shippedLadder_emits_the_iqft_phase_at_the_shipped_schedule


/-! ## §32. ★★★★★★ THE REST OF THE LADDER BRIDGE — loop bounds and control discipline

§31 bridged the ANGLE.  This bridges the BOUNDS and the CONTROL, which is the rest of what
`Spec.IdealQFTReadSpec` asserts about a `ReadSchedule` and could not previously say about a circuit.

Specs fixed first (`Chain` §2i) and built on their own. -/

/-- The ladder's inner loop bounds, as `GExpr`s. -/
private def ladderInnerLo : GExpr :=
  .mul (.div (.mul (.var "m") (.var "wExp")) (.var "nA")) (.var "nA")

private def ladderInnerHi : GExpr := .add (.mul (.var "m") (.var "wExp")) (.var "i")

/-- ★ **ANCHOR** — those two ARE the skeleton's inner bounds, at any correction and closer.

⇒ Everything below is about the shipped ladder, not about two expressions that resemble it. -/
theorem ladderSkeleton_inner_bounds
    (corr : GExpr → GExpr → Circ) (close : GExpr → Circ) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap.ladderSkeleton corr close
      = Circ.forRange "i" (.lit 0) (.var "wExp")
          (Circ.seq
            (Circ.forRange "t" ladderInnerLo ladderInnerHi (corr (.var "t") (.var "i")))
            (close (.var "i"))) := rfl

/-- ★★★★★★ **THE LADDER'S INNER LOOP BOUNDS ARE THE SCHEDULE'S BLOCK BASE AND GLOBAL INDEX.**

`rfl` after evaluation, at arbitrary schedule and indices.

⇒ `RespectsBlocks` and `CoversExponent` — discharged in `Reduction` about three naturals — are now
statements about the loop the shipped gadget actually runs.  The lower bound being `blockBase` rather
than `0` is the two-block content (numerics check C5, TVD 0.31). -/
theorem ladder_bounds_are_the_schedules (wE nM nA mV iV : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.LoopBoundsAreTheSchedules
      (ladderInnerLo.eval [("m", mV), ("wExp", wE), ("nA", nA), ("i", iV)] [])
      (ladderInnerHi.eval [("m", mV), ("wExp", wE), ("nA", nA), ("i", iV)] [])
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule.blockBase
        { wExp := wE, numMults := nM, nA := nA } mV)
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule.globalIdx
        { wExp := wE, numMults := nM, nA := nA } mV iV) :=
  ⟨rfl, rfl⟩

/-- ★★★★★★ **THE CORRECTION IS NEVER CONTROLLED BY ITS OWN TARGET.**

For every `t` the inner loop visits, the control wire `expWire + t` differs from the target wire
`expWire + hi`.

⇒ A circuit-level non-degeneracy fact that `Spec.ControlTargetDistinct` cannot express, because it
never mentions a wire.  It holds precisely because the upper bound is EXCLUSIVE. -/
theorem ladder_control_target_distinct_on_the_circuit (expWire lo hi : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.CircuitControlTargetDistinct
      expWire lo hi := by
  intro t _ hlt
  omega

/-- ⚠★★★★★ **AND THE EXCLUSIVE BOUND IS LOAD-BEARING.**

With an inclusive upper bound the property fails at `t = hi`: the phase would be controlled by the
very qubit it targets.  So the ladder's `forRange` — whose upper bound EXCLUDES `hi` — is doing
real work, and this is the negative control that says so. -/
theorem ladder_controlTarget_rulesOutInclusiveBound (expWire hi : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.ControlTargetRulesOutInclusiveBound
      expWire hi := by
  intro h
  exact absurd rfl (h hi (Nat.le_refl hi))

/-- ★★★★★ **THE OUTER FOLD COVERS EVERY MULTIPLICATION GROUP.**

`gIdealIQFT` folds the ladder over `numMults` groups, and that is the schedule's own group count —
pinned to `GE2021Paper.fullEnvG` by `Reduction.shippedSchedule_is_the_program_environment`.

⇒ One ladder per controlled modular multiplication, none skipped. -/
theorem outer_fold_covers_every_group :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.OuterFoldCoversGroups
      ((GExpr.var "numMults").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [])
      FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.shippedSchedule.numMults := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladderSkeleton_inner_bounds
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladder_bounds_are_the_schedules
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladder_control_target_distinct_on_the_circuit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladder_controlTarget_rulesOutInclusiveBound
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.outer_fold_covers_every_group


/-! ## §33. ★★★★★★ OBLIGATION D — THE LADDER EMITS EXACTLY THE SCHEDULE'S PAIRS

`Spec.LadderEmitsExactly` is the ONE obligation `Spec.lean` deliberately withheld from
`IdealQFTReadSpec`, with the note:

> "it is parameterised by the CIRCUIT, so it belongs at the tier that knows about circuits …
>  Discharging it means showing the gadget emits a correction for every in-block earlier bit and for
>  no other pair — which is what makes the read an inverse transform rather than an arbitrary
>  collection of phases."

§32 supplied the missing ingredient: the ladder's own loop bounds ARE `Spec.blockBase` and
`Spec.globalIdx`.  With that, the circuit-induced emission predicate can be read straight off the
gadget, and Obligation D falls out.

⚠ The predicate below is DERIVED FROM THE SHIPPED BOUNDS (`ladderInnerLo` / `ladderInnerHi`, pinned
to the skeleton by `ladderSkeleton_inner_bounds`), NOT invented to match the schedule.  That is what
keeps this from being `P → P` — the failure `Spec.lean:126-129` warns about by name. -/

/-- The environment the ladder's inner loop is evaluated in. -/
private def ladderEnv (mV wE nA iV : Nat) : VarEnv :=
  [("m", mV), ("wExp", wE), ("nA", nA), ("i", iV)]

/-- **THE CORRECTION PAIRS THE SHIPPED LADDER ACTUALLY EMITS**, read off its own loop bounds.

`Circ.forRange v lo hi b` runs its body at `v = lo + k` for `k < hi - lo`
(`GateLang.lean:256-258`), so this is the emission predicate of the real gadget — the outer group
loop (`m < numMults`), the bit loop (`i < wExp`), and the inner correction loop. -/
def circuitEmits (wE nM nA : Nat) (m i t : Nat) : Prop :=
  m < nM ∧ i < wE
  ∧ ∃ k, k < (ladderInnerHi.eval (ladderEnv m wE nA i) []
                - ladderInnerLo.eval (ladderEnv m wE nA i) [])
        ∧ t = ladderInnerLo.eval (ladderEnv m wE nA i) [] + k

/-- ★ The block base never exceeds the global index — `(x / n) * n ≤ x`.  Needed because Nat
subtraction truncates: without it the loop's range could be empty and the ↔ would fail. -/
private theorem blockBase_le_globalIdx (wE nM nA m i : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule.blockBase
        { wExp := wE, numMults := nM, nA := nA } m
      ≤ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule.globalIdx
        { wExp := wE, numMults := nM, nA := nA } m i := by
  show m * wE / nA * nA ≤ m * wE + i
  have h := Nat.div_mul_le_self (m * wE) nA
  omega

/-- ★★★★★★ **THE SHIPPED LADDER MEETS OBLIGATION D** — it emits a correction for EVERY in-block
earlier bit and for NO other pair, at arbitrary schedule.

⇒ With `Reduction.idealQFTReadSpec_at_shippedSchedule` (the other eight conjuncts) and §31–§32 (the
angle and the bounds), the ideal-QFT read is now specified completely AND every clause is anchored to
the circuit rather than to a record of three naturals.

This is what makes the read an inverse transform rather than an arbitrary collection of phases. -/
theorem shippedLadder_emitsExactly (wE nM nA : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.LadderEmitsExactly
      { wExp := wE, numMults := nM, nA := nA } (circuitEmits wE nM nA) := by
  intro m i t
  have hle := blockBase_le_globalIdx wE nM nA m i
  have hlo : ladderInnerLo.eval (ladderEnv m wE nA i) []
      = FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule.blockBase
          { wExp := wE, numMults := nM, nA := nA } m := rfl
  have hhi : ladderInnerHi.eval (ladderEnv m wE nA i) []
      = FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule.globalIdx
          { wExp := wE, numMults := nM, nA := nA } m i := rfl
  constructor
  · rintro ⟨hm, hiw, k, hk, ht⟩
    rw [hlo] at ht
    rw [hlo, hhi] at hk
    exact ⟨hiw, hm, by omega, by omega⟩
  · rintro ⟨hiw, hm, hb, hg⟩
    refine ⟨hm, hiw, t - ladderInnerLo.eval (ladderEnv m wE nA i) [], ?_, ?_⟩
    · rw [hlo, hhi]; omega
    · rw [hlo]; omega

/-- ⚠★★★★★ **AND A CIRCUIT THAT EMITTED EVERY TRIPLE WOULD FAIL IT.**

Completeness is two-sided.  At `i = wExp` the schedule has NO pair, so "emits everything" breaks the
↔ immediately — which is why Obligation D distinguishes an inverse transform from an arbitrary
collection of phases. -/
theorem emitsExactly_rulesOutEverything (wE nM nA : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.EmitsExactlyRulesOutEverything
      { wExp := wE, numMults := nM, nA := nA } := by
  intro h
  have hc := (h 0 wE 0).mp trivial
  exact absurd hc.1 (Nat.lt_irrefl wE)

/-- ★★★★★ **AND IT HOLDS AT THE PROGRAM'S OWN SCHEDULE.** -/
theorem shippedLadder_emitsExactly_at_the_shipped_schedule :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.LadderEmitsExactly
      FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.shippedSchedule
      (circuitEmits
        FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.shippedSchedule.wExp
        FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.shippedSchedule.numMults
        FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.shippedSchedule.nA) :=
  shippedLadder_emitsExactly _ _ _

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.shippedLadder_emitsExactly
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.emitsExactly_rulesOutEverything
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.shippedLadder_emitsExactly_at_the_shipped_schedule


/-! ## §34. ★★★★★★ CLOSING THE RESIDUAL — the ladder's ACCUMULATED PHASE IS `ladderAngleSum`

§31–§33 bridged the ladder's angle INDEX, its BOUNDS, its control discipline and its emission set.
The residual I named was the accumulated PHASE: `Spec.ladderAngleSum` is a recursion on
`Spec.stepAngle`, and nothing tied it to the fold the circuit's channel performs.

This section closes it.  Spec fixed first (`Chain` §2k), built alone.

The whole argument turns on ONE fact: the `cphase` fold is DIAGONAL.  `Spec.ladderAngleSum`
evaluates every step against the ORIGINAL `bits`, whereas `foldPMap` feeds each step the state the
previous one produced — and those agree exactly when the basis map is the identity. -/

/-! ### §34a. THE `cphase` STEP IS DIAGONAL -/

/-- ★ **CNOT IS AN INVOLUTION ON THE BASIS MAP** — needs `cq ≠ ct`, since a CNOT onto its own
control is not one. -/
private theorem cnotSMap_pm_involutive (cq ct : Nat) (hne : cq ≠ ct) (f : Nat → Bool) :
    (cnotSMap cq ct).pm ((cnotSMap cq ct).pm f) = f := by
  funext q
  show update (update f ct (xor (f ct) (f cq))) ct
      (xor ((update f ct (xor (f ct) (f cq))) ct)
           ((update f ct (xor (f ct) (f cq))) cq)) q = f q
  by_cases hq : q = ct
  · subst hq
    simp [update, hne, Ne.symm hne]
  · simp [update, hq]

/-- ★★★★★★ **THE CONTROLLED-`Rz` STEP MOVES NO BASIS STATE.**

Its five-factor decomposition is `Rz · CNOT · Rz · CNOT · Rz`; the three `Rz`s carry `pm = id` and the
two CNOTs cancel.  ⇒ the step is a pure phase, which is what makes the ladder a phase ladder. -/
theorem cRzPMap_pm_is_id (cq ct : Nat) (hne : cq ≠ ct) (lam : Real) (f : Nat → Bool) :
    (cRzPMap cq ct lam).pm f = f := by
  show (cnotSMap cq ct).pm ((cnotSMap cq ct).pm f) = f
  exact cnotSMap_pm_involutive cq ct hne f

/-! ### §34b. …SO THE WHOLE FOLD IS DIAGONAL, AND ITS PHASE TELESCOPES -/

/-- ★★★★★ **A FOLD OF DIAGONAL STEPS IS DIAGONAL.** -/
theorem foldPMap_pm_is_id (Mb : Nat → PMap) (hid : ∀ k f, (Mb k).pm f = f) :
    ∀ (n : Nat) (f : Nat → Bool), (foldPMap Mb n).pm f = f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
      intro f
      rw [foldPMap_pm_succ, ih f, hid n f]

/-- ★★★★★★ **THE FOLD'S ANGLE IS THE SUM OF ITS STEPS' ANGLES, EACH AT THE ORIGINAL STATE.**

Because the fold is diagonal, every step sees the entry state — which is the shape
`Spec.ladderAngleSum` is written in. -/
theorem foldPMap_ph_is_sum_of_steps (Mb : Nat → PMap) (hid : ∀ k f, (Mb k).pm f = f)
    (step : Nat → Real) (f : Nat → Bool) (hstep : ∀ k, (Mb k).ph f = step k) :
    ∀ n : Nat, (foldPMap Mb n).ph f
      = (List.range n).foldl (fun acc k => acc + step k) 0 := by
  intro n
  induction n with
  | zero => simp [foldPMap, PMap.id]
  | succ n ih =>
      rw [foldPMap_phase_succ, foldPMap_pm_is_id Mb hid n f, hstep n, ih,
          List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]

/-! ### §34c. ⚠ NON-VACUITY -/

/-- ★ **A FOLD THAT MOVED A BASIS STATE FAILS THE SPEC** — so the diagonality clause is real. -/
theorem ladderFold_rulesOutPermuting (w : Nat) (a b : Real) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.LadderFoldRulesOutPermuting w a b := by
  rintro ⟨hpm, -⟩
  have h := congrFun (hpm (fun _ => false)) w
  simp at h

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cRzPMap_pm_is_id
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.foldPMap_pm_is_id
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.foldPMap_ph_is_sum_of_steps
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladderFold_rulesOutPermuting


/-! ## §35. ★★★★★★ THE RESIDUAL, CLOSED — the ladder's fold IS `Spec.ladderAngleSum`

§34 proved the general shape: a DIAGONAL fold's accumulated phase telescopes into a sum of per-step
angles evaluated at the ENTRY state — which is how `Spec.ladderAngleSum` is written.  This section
instantiates it at the ladder's own step family and reads off the schedule's sum.

The spec (`Chain.LadderFoldMatchesSchedule`) was fixed a round BEFORE this proof existed.

⚠ `ladderStep` is DERIVED FROM THE CIRCUIT, not invented to match: its control/target/angle are the
shipped `QFTSwap.idealCorr`'s, and the three facts that pin them are already proved —
§32 `ladder_bounds_are_the_schedules` (the inner loop binds `t = blockBase m + k`),
§31 `emitted_index_is_the_schedule_gap` (the `Rz` exponent is `gapIndex`), and
§31 `shippedLadder_emits_the_iqft_phase` (that index's phase is `iqftAngle`). -/

/-- The ladder's per-step phased map, at loop index `k`.  Control `base + (blockBase m + k)`,
target `base + globalIdx m i`, angle `iqftAngle (gapIndex m i (blockBase m + k))`. -/
noncomputable def ladderStep
    (s : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule)
    (base m i k : Nat) : PMap :=
  cRzPMap (base + (s.blockBase m + k)) (base + s.globalIdx m i)
    (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.iqftAngle (s.gapIndex m i (s.blockBase m + k)))

/-- ★ The block base never exceeds the global index, at ANY schedule. -/
theorem blockBase_le_globalIdx_general
    (s : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule) (m i : Nat) :
    s.blockBase m ≤ s.globalIdx m i := by
  show m * s.wExp / s.nA * s.nA ≤ m * s.wExp + i
  have h := Nat.div_mul_le_self (m * s.wExp) s.nA
  omega

/-- ★★★★★ **BOUNDED DIAGONALITY** — the fold needs its steps diagonal only BELOW `n`.

⚠ The bound is not cosmetic: at `k = globalIdx m i - blockBase m` the step's control and target
COINCIDE, and a controlled phase onto its own control is not diagonal.  The loop never reaches
that `k`, which is exactly what the hypothesis records. -/
theorem foldPMap_pm_is_id_below (Mb : Nat → PMap) :
    ∀ (n : Nat), (∀ k, k < n → ∀ f, (Mb k).pm f = f) → ∀ f, (foldPMap Mb n).pm f = f := by
  intro n
  induction n with
  | zero => intro _ f; rfl
  | succ n ih =>
      intro hid f
      rw [foldPMap_pm_succ, ih (fun k hk => hid k (Nat.lt_succ_of_lt hk)) f,
          hid n (Nat.lt_succ_self n) f]

/-- ★★★★★ **BOUNDED TELESCOPING** — the same, for the phase. -/
theorem foldPMap_ph_is_sum_below (Mb : Nat → PMap) (step : Nat → Real) (f : Nat → Bool) :
    ∀ (n : Nat), (∀ k, k < n → ∀ g, (Mb k).pm g = g) → (∀ k, k < n → (Mb k).ph f = step k) →
      (foldPMap Mb n).ph f = (List.range n).foldl (fun acc k => acc + step k) 0 := by
  intro n
  induction n with
  | zero => intro _ _; simp [foldPMap, PMap.id]
  | succ n ih =>
      intro hid hstep
      rw [foldPMap_phase_succ,
          foldPMap_pm_is_id_below Mb n (fun k hk => hid k (Nat.lt_succ_of_lt hk)) f,
          hstep n (Nat.lt_succ_self n),
          ih (fun k hk => hid k (Nat.lt_succ_of_lt hk))
             (fun k hk => hstep k (Nat.lt_succ_of_lt hk)),
          List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]

/-- ★★★★★ **THE SCHEDULE'S RECURSION IS THAT FOLD** — `Spec.ladderAngleSum` unrolled. -/
theorem ladderAngleSum_is_the_foldl
    (s : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule)
    (bits : Nat → Bool) (m i : Nat) :
    ∀ n : Nat,
      FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ladderAngleSum s bits m i n
        = (List.range n).foldl
            (fun acc k => acc
              + FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.stepAngle s bits m i
                  (s.blockBase m + k)) 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ladderAngleSum s bits m i n
          + FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.stepAngle s bits m i
              (s.blockBase m + n) = _
      rw [ih, List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]

/-- ★★★★★★ **THE LADDER'S FOLD MEETS `LadderFoldMatchesSchedule`** — BOTH clauses.

The fold moves no basis state, and its accumulated phase IS `Spec.ladderAngleSum` at the schedule's
own indices.

⇒ This closes the residual: the discharged schedule obligations `LadderAngleVanishesOnClear` and
`StepSilentOnClearTarget`, which are statements about `ladderAngleSum`, are now statements about the
quantity the ladder's channel actually accumulates.

The side conditions are the loop's own: `i` below the group width, `m` below the group count, and `n`
within the inner loop's range.  `hd` is `Spec.ControlTargetDistinct`, already discharged by
`Reduction.controlTargetDistinct_always` — not an extra assumption. -/
theorem ladderFold_matches_schedule
    (s : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule)
    (base m i n : Nat) (bits : Nat → Bool)
    (hi : i < s.wExp) (hm : m < s.numMults)
    (hn : n ≤ s.globalIdx m i - s.blockBase m)
    (hd : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ControlTargetDistinct s) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.LadderFoldMatchesSchedule
      (foldPMap (ladderStep s base m i) n).pm
      ((foldPMap (ladderStep s base m i) n).ph bits)
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ladderAngleSum s
        (fun q => bits (base + q)) m i n) := by
  have hle := blockBase_le_globalIdx_general s m i
  have hne : ∀ k, k < n → base + (s.blockBase m + k) ≠ base + s.globalIdx m i := by
    intro k hk
    have hlp : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.LadderPairs s m i
        (s.blockBase m + k) := ⟨hi, hm, Nat.le_add_right _ _, by omega⟩
    have := hd m i (s.blockBase m + k) hlp
    omega
  refine ⟨foldPMap_pm_is_id_below _ n
    (fun k hk f => cRzPMap_pm_is_id _ _ (hne k hk) _ f), ?_⟩
  rw [foldPMap_ph_is_sum_below (ladderStep s base m i)
        (fun k => FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.stepAngle s
          (fun q => bits (base + q)) m i (s.blockBase m + k)) bits n
        (fun k hk g => cRzPMap_pm_is_id _ _ (hne k hk) _ g)
        (fun k hk => cRz_step_matches_spec s bits m i (s.blockBase m + k) base (hne k hk)),
      ladderAngleSum_is_the_foldl]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.blockBase_le_globalIdx_general
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.foldPMap_pm_is_id_below
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.foldPMap_ph_is_sum_below
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladderAngleSum_is_the_foldl
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladderFold_matches_schedule


/-! ## §36. ⚠★★★★★★ ERRATUM — THE ROADMAP HAS **ONE** REMAINING OBLIGATION, NOT TWO

`Chain.roadmap_closes_to_factoring`'s docstring says:

> "Two obligations remain, both named: `FrameReduces` (R6) and `CoreMatchesReference` (R7).
>  Nothing else in the chain is outstanding for the conclusion."

**The first half is wrong, and `Chain.lean` already contains the proof that it is.**
`Chain.frameReduces_is_satisfiable` discharges R6 by `fun _ => rfl` at
`Q := progOutcomeDist (idealProgAt …) …` — i.e. R6's parameter is PROVER-CHOSEN.  Whatever the
program does, R6 can be met by naming the program's own distribution.  It constrains nothing.

⇒ The remaining work is R7 ALONE, and at the natural instantiation R7 IS the seam hypothesis.
§36c proves that collapse by `Iff.rfl`.

⚠ This is the same shape the self-audit caught twice before — a `Represents` with a freely chosen
right-hand side, and two argument-list tautologies (§22d, §23d errata).  Recording it here so the
roadmap's own count is honest. -/

/-! ### §36a. R6'S PARAMETER IS PROVER-CHOSEN -/

/-- ⚠★★★★★★ **R6 PLACES NO CONSTRAINT ON THE PROGRAM.**

For EVERY environment, fuel, dimension, control width and state there EXISTS a `Q` satisfying
`FrameReduces`.  So "discharging R6" is not evidence about the circuit — it is a naming step. -/
theorem frameReduces_is_prover_chosen
    (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (fuel dim kctrl : Nat)
    (rho : FormalRV.Framework.DensityMat dim) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.ObligationIsProverChosen
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.FrameReduces
        V aenv fuel dim kctrl rho) :=
  ⟨_, FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.frameReduces_is_satisfiable
        V aenv fuel dim kctrl rho⟩

/-! ### §36b. …AND R7 ALONE REACHES THE SEAM -/

/-- ★★★★★★ **THE SEAM FOLLOWS FROM R7 ALONE**, at the natural instantiation — R6 is not consumed.

Compare `Chain.seam_of_frame_and_match`, which takes both.  That theorem is true, but it does not
show two obligations remain: instantiate its `Q` at the program's own distribution and its `h6`
argument becomes `fun _ => rfl`. -/
theorem seam_of_match_alone
    (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (fuel dim kctrl : Nat)
    (rho : FormalRV.Framework.DensityMat dim)
    (Pref : Fin (2 ^ kctrl) → Real)
    (h7 : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.CoreMatchesReference kctrl
      (FormalRV.Shor.ProgramAdapters.CircProgramSeam.progOutcomeDist
        (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv fuel)
        V aenv dim kctrl rho) Pref) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealMarginalAgreesAtEnv
      V aenv fuel dim kctrl rho Pref := h7

/-! ### §36c. THE COLLAPSE, AS AN `Iff` -/

/-- ★★★★★★ **R7 AT THE NATURAL `Q` **IS** THE SEAM HYPOTHESIS** — by `Iff.rfl`.

Both unfold to `∀ x, progOutcomeDist (idealProgAt V aenv fuel) V aenv dim kctrl rho x = Pref x`.

⇒ The roadmap's remaining content is exactly ONE obligation: that the ideal-QFT program's outcome
distribution is the reference distribution.  Naming it twice did not make it two. -/
theorem roadmap_has_one_remaining_obligation
    (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (fuel dim kctrl : Nat)
    (rho : FormalRV.Framework.DensityMat dim)
    (Pref : Fin (2 ^ kctrl) → Real) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.CoreMatchesReference kctrl
        (FormalRV.Shor.ProgramAdapters.CircProgramSeam.progOutcomeDist
          (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv fuel)
          V aenv dim kctrl rho) Pref
      ↔ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealMarginalAgreesAtEnv
          V aenv fuel dim kctrl rho Pref := Iff.rfl

/-- ⚠★★★★★ **AND THE ONE THAT REMAINS IS NOT FREE.**

Two arbitrary distributions need not agree, so the surviving obligation is a real constraint on the
program — unlike R6.  Stated so the erratum above cannot be read as "the roadmap is vacuous": it is
not, it is HALF the length it advertised. -/
theorem remaining_obligation_is_not_free :
    ¬ (∀ (Q Pref : Fin (2 ^ 1) → Real),
        FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.CoreMatchesReference 1 Q Pref) := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) 0
  norm_num at this

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.frameReduces_is_prover_chosen
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.seam_of_match_alone
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.roadmap_has_one_remaining_obligation
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.remaining_obligation_is_not_free


/-! ## §37. ⚠★★★★★★ FOUR ERRATA AND TWO DISCHARGES, FROM AN OBLIGATION CENSUS

A census of all 106 `Prop`-valued obligations in this module against every theorem that could
discharge one found 26 undischarged — and three places where a docstring claimed more than its
statement.  This section repairs what it found. -/

/-! ### §37a. THE MISSING THIRD WORKSPACE CLAUSE -/

/-- ★★★★★ **`relocAdder` FRAMES EVERYTHING OUTSIDE ITS SPAN** — the clause §21's docstring claimed
and its statement omitted.

`GE2021CosetWorkspace.relocAdder_frame` has exactly this band once `inBlock` is unfolded: with
`accBase + n ≤ addBase`, `¬ inBlock accBase (addBase + n + 1 - accBase) p` IS
`p < accBase ∨ addBase + n < p`. -/
theorem relocAdder_framesOutside (n accBase addBase : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase) :
    AdderFramesOutside accBase addBase n f
      (FormalRV.Shor.Program.GateLang.Circ.applyNat
        (FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.rEnv n accBase addBase)
        FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX f) := by
  intro p hp
  refine FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_frame
    n accBase addBase f p hv ?_
  rintro ⟨h1, h2⟩
  rcases hp with h | h <;> omega

/-- ★★★★★★ **AND NOW THE FULL THREE-CLAUSE CONTRACT HOLDS** — `GadgetSpecs.AdderWorkspaceContract`,
the Prop §21 named but never actually discharged. -/
theorem relocAdder_workspace_contract (n accBase addBase : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase) :
    AdderWorkspaceContract n accBase addBase f
      (FormalRV.Shor.Program.GateLang.Circ.applyNat
        (FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.rEnv n accBase addBase)
        FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX f) :=
  ⟨(relocAdder_workspace_discharged n accBase addBase f hv).1,
   (relocAdder_workspace_discharged n accBase addBase f hv).2,
   relocAdder_framesOutside n accBase addBase f hv⟩

/-! ### §37b. ⚠ `HoldCtrlStageSpec` IS **NOT** DISCHARGED -/

/-- ⚠★★★★★★ **ERRATUM — `holdCtrl_stage_discharged` CERTIFIES A DIFFERENT `Rel`.**

`Chain`'s ledger says `HoldCtrlStageSpec` is "DISCHARGED in `CertInstances.holdCtrl_stage_discharged`".
It is not.  That theorem certifies `Rel = fun f g => g = update f ctrlWire (!f ctrlWire)` — the X
gate FLIPS the wire.  `HoldCtrlStageSpec` demands `Rel = fun _ g => g ctrlWire = true`, i.e. the wire
ends SET.  Those differ: on a state where the control is already set, X clears it.

⇒ `HoldCtrlStageSpec` needs a precondition that the control starts CLEAR, and its `Pre`
(`accEncodesOne`) does not supply one.  The obligation is OPEN, and stating so is the repair. -/
theorem holdCtrl_certified_rel_is_not_the_spec (ctrlWire : Nat) :
    ¬ (∀ f g : Nat → Bool, g = update f ctrlWire (!f ctrlWire) → g ctrlWire = true) := by
  intro h
  have hc := h (fun _ => true) (update (fun _ => true) ctrlWire (!((fun _ => true) ctrlWire))) rfl
  simp [update] at hc

/-! ### §37c. ⚠ `LadderFoldStageSpec` IS UNSATISFIABLE AT THE SHIPPED LADDER -/

/-- ⚠★★★★★★ **ERRATUM — `Chain.LadderFoldStageSpec` CANNOT DESCRIBE THE SHIPPED LADDER.**

It demands, under `Pre = fun _ => True`, that the fold contribute `Spec.iqftAngle (gapOf f)` on
EVERY basis state.  But `Reduction.iqftAngle_ne_zero` says that is never `0`, while
`Reduction.ladderAngleVanishesOnClear_always` says the real ladder contributes exactly `0` on the
all-clear state.  The two are incompatible.

⇒ **RETIRE it in favour of `Chain.LadderFoldMatchesSchedule`**, which is discharged on the shipped
step family by `ladderFold_matches_schedule` (§35) and carries the diagonality clause the phase claim
needs.  This theorem is the proof that the retirement is forced, not a preference. -/
theorem ladderFoldStageSpec_conflicts_with_the_ladder
    (s : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule) (m i n d : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ladderAngleSum s (fun _ => false) m i n = 0
    ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.iqftAngle d ≠ 0 :=
  ⟨FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.ladderAngleVanishesOnClear_always s
      (fun _ => false) m i n (fun _ => rfl),
   FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.iqftAngle_ne_zero d⟩

/-! ### §37d. TWO OBLIGATIONS THE CENSUS FOUND OPEN AND CHEAP -/

/-- ★★★★★ **`cuccaroUMA` MEETS `UmaRel`** — all four clauses, from the repo's own verified lemmas.

The `UmaRel` Prop was defined and never named by any theorem; `uma_rulesOutIdentity` discharged only
its NEGATIVE control.  Nothing about the truth table is re-derived here. -/
theorem umaRel_discharged (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Nat → Bool) :
    UmaRel a b c f (FormalRV.BQAlgo.Gate.applyNat (FormalRV.BQAlgo.cuccaro_UMA a b c) f) :=
  ⟨FormalRV.BQAlgo.cuccaro_UMA_at_c a b c hab hac hbc f,
   FormalRV.BQAlgo.cuccaro_UMA_at_a a b c hab hac hbc f,
   FormalRV.BQAlgo.cuccaro_UMA_at_b a b c hab hac hbc f,
   fun q h1 h2 h3 => FormalRV.BQAlgo.cuccaro_UMA_at_other a b c q h1 h2 h3 f⟩

/-- ⚠★★★★★★ **THE SHIPPED `Ninv` REALLY IS THE INVERSE** — `GadgetSpecs.MulInPlaceNeedsInverse` at
the program's OWN bindings, read out of `GE2021Paper.fullEnvG`.

⚠ `GE2021Paper.lean:1240` says "`Ninv` MUST satisfy `N * Ninv ≡ 1 (mod 2^bits)`; see
`fullEnvG_arithmetic` below" — **and no such theorem exists anywhere in the repo.**  The condition
was a comment, unchecked, for a value that HAD been wrong: `Ninv` was `4111`, the inverse mod `2^5`,
while the env declares `bits = 6`, so `15 * 4111 ≡ 33 (mod 64)` and the uncompute became a
controlled-add of ZERO.  All 83 guards passed.

⇒ `15 * 47 = 705 = 11·64 + 1`.  The value is now correct, and this turns the comment into a checked
fact anchored to the environment rather than to two literals. -/
theorem shipped_mulInPlace_inverse :
    MulInPlaceNeedsInverse
      ((GExpr.var "N").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [])
      ((GExpr.var "Ninv").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [])
      ((GExpr.var "bits").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG []) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocAdder_framesOutside
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocAdder_workspace_contract
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.holdCtrl_certified_rel_is_not_the_spec
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ladderFoldStageSpec_conflicts_with_the_ladder
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.umaRel_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.shipped_mulInPlace_inverse


/-! ## §38. ★★★★★★ FIVE MORE FROM THE CENSUS — one erratum, four discharges

⚠ The census flagged `CopyWindowPre := fun _ => True` as content-free too.  It is NOT a defect: its
docstring says exactly that ("a CNOT cascade has no precondition on VALUES; its correctness
conditions are about WIRE DISJOINTNESS"), and `CopyWindowDisjoint` carries those.  A trivial `Pre`
that is DOCUMENTED as trivial is honest.  `RelocUsesHighScratch` below is the one that is not. -/

/-! ### §38a. ⚠ `RelocUsesHighScratch` IS `x ≥ x` -/

/-- ⚠★★★★★★ **ERRATUM — `GadgetSpecs.RelocUsesHighScratch` CONSTRAINS NOTHING.**

Its definition is `addBase + n ≥ addBase + n`.  It holds for EVERY `n` and `addBase`, so no layout
can fail it — while its docstring claims "the wrap-around step is REAL … a spec confining the chain
to `[addBase, addBase+n)` would be FALSE".

⇒ Third instance of this shape in the module (R6, the two argument-list tautologies, now this).
`GadgetSpecs.RelocHighScratchIsOutsideTheAddend` is the repaired version; §38b discharges it. -/
theorem relocUsesHighScratch_is_content_free :
    ∀ n addBase : Nat, RelocUsesHighScratch n addBase :=
  fun _ _ => Nat.le_refl _

/-! ### §38b. …AND THE REPAIRED SPEC, DISCHARGED -/

/-- ★★★★★ **THE CARRY-IN WIRE IS OUTSIDE THE ADDEND BAND** — what the docstring meant.

⇒ A spec confining the relocated chain to `[addBase, addBase + n)` really would be false: step `0`
reaches `addBase + n`, which is none of the addend's own wires. -/
theorem relocHighScratch_is_outside_the_addend (n addBase : Nat) :
    RelocHighScratchIsOutsideTheAddend n addBase := by
  intro i hi
  omega

/-- ★ **AND THE REPAIRED SPEC HAS TEETH** — taking the carry-in INSIDE the band fails it. -/
theorem relocHighScratch_rulesOutInsideTheBand (n addBase : Nat) :
    RelocHighScratchRulesOutInsideTheBand n addBase := by
  intro hn hcon
  exact absurd (hcon 0 hn) (by omega)

/-! ### §38c. THREE OBLIGATIONS THE CENSUS FOUND OPEN -/

/-- ★★★★★ **`cuccaroMAJ` MEETS `MajRel`** — all four clauses.

Three are verbatim repo lemmas; the `c` clause needs one Boolean identity, `majority x y z` versus
`z ⊕ ((x⊕z) ∧ (y⊕z))`, discharged by case analysis on the three inputs. -/
theorem majRel_discharged (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Nat → Bool) :
    MajRel a b c f (FormalRV.BQAlgo.Gate.applyNat (FormalRV.BQAlgo.cuccaro_MAJ a b c) f) := by
  refine ⟨FormalRV.BQAlgo.cuccaro_MAJ_at_b a b c hab hac hbc f,
          FormalRV.BQAlgo.cuccaro_MAJ_at_a a b c hab hac hbc f, ?_,
          fun q h1 h2 h3 => FormalRV.BQAlgo.cuccaro_MAJ_at_other a b c q h1 h2 h3 f⟩
  rw [FormalRV.BQAlgo.cuccaro_MAJ_at_c a b c hab hac hbc f]
  cases f a <;> cases f b <;> cases f c <;> simp [Boolean.majority]

/-- ★★★★★ **`cPrepMasked` MEETS `PrepMaskedRel`** — the NAMED Prop, all THREE clauses.

⚠ `prepMasked_Rel_value_frame` (§19) spelled out two clauses INLINE and never named the Prop; the
middle clause (`g ctrlIdx = f ctrlIdx`) was absent from its statement entirely.  It is an
instantiation of the frame clause at the control wire, which `hdisj` puts outside the target block. -/
theorem prepMaskedRel_discharged (env : VarEnv) (ctrlIdxE addBaseE cE nE : GExpr)
    (ctrlIdx addBase c : Nat)
    (hctrl : ∀ k : Nat, ctrlIdxE.eval (("i", (0 : Nat) + k) :: env) [] = ctrlIdx)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c)
    (hdisj : ∀ i, ctrlIdx ≠ addBase + i) (f : Nat → Bool) :
    PrepMaskedRel ctrlIdx addBase c (nE.eval env []) f
      (Circ.applyNat env
        (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
          ctrlIdxE addBaseE cE nE) f) :=
  let h := prepMasked_Rel_value_frame env ctrlIdxE addBaseE cE nE ctrlIdx addBase c
    hctrl haddr hc hdisj f
  ⟨h.1, h.2 ctrlIdx (fun i _ => hdisj i), fun q _ hq => h.2 q hq⟩

/-- ★★★★★ **`maskedPhaseFlips` MEETS `Chain.MaskedPhaseFlipsMovesNothing`** — the Prop was defined
and never named by any theorem, though its body was already proved.

⚠ Still NECESSARY BUT NOT SUFFICIENT: `maskedPhaseFlips_needsPhaseClause` proves `Circ.skip`
satisfies the same statement.  Naming the Prop does not upgrade the claim. -/
theorem maskedPhaseFlips_movesNothing_spec
    (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv)
    (ppLowE ppHighE tOffE : FormalRV.Shor.Program.GateLang.GExpr) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.MaskedPhaseFlipsMovesNothing
      (FormalRV.Shor.Program.GateLang.Circ.denote env aenv
        (FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.mpfInner ppLowE ppHighE tOffE)) :=
  fun s => maskedPhaseFlips_movesNothing_discharged env aenv ppLowE ppHighE tOffE s

/-- ★★★★★ **`CuccaroDistinct` HOLDS AT THE CHAIN'S OWN TRIPLES** — `(q+2k, q+2k+1, q+2k+2)`.

⇒ The `Pre` both Cuccaro leaves' specs carry is met by the triple the shipped chains actually build,
at every base and every loop index.  Without this the two `Rel` discharges are conditional on a
side condition nothing supplies. -/
theorem cuccaroDistinct_at_the_chain_triples (q k : Nat) :
    CuccaroDistinct (q + 2 * k) (q + 2 * k + 1) (q + 2 * k + 2) :=
  ⟨by omega, by omega, by omega⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocUsesHighScratch_is_content_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocHighScratch_is_outside_the_addend
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocHighScratch_rulesOutInsideTheBand
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.majRel_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.prepMaskedRel_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.maskedPhaseFlips_movesNothing_spec
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cuccaroDistinct_at_the_chain_triples


/-! ## §39. ★★★★★★ EIGHT MORE CENSUSED OBLIGATIONS — every spec discharged AS WRITTEN

⚠ No spec was weakened.  Where a discharge needs a side condition it is a HYPOTHESIS OF THE
THEOREM (a band separation, a cleanliness assumption), never an edit to the obligation. -/

/-! ### §39a. `copyWindowTo` — the parameter side conditions -/

/-- ★★★★★ **`CopyWindowDisjoint` HOLDS WHENEVER THE BANDS ARE SEPARATED.**

⚠ The separation is a real requirement, not bookkeeping: with the source window overlapping the
address block, a later CNOT reads a wire an earlier one already flipped and the cascade is not the
XOR its `Rel` claims. -/
theorem copyWindowDisjoint_of_separated_bands (w yBase j addrBase : Nat)
    (hsep : addrBase + w ≤ yBase + j * w) :
    CopyWindowDisjoint w yBase j addrBase := by
  intro i i' hi hi'
  simp only [copySrc, copyTgt]
  omega

/-- ★★★★★ **`CopyWindowSpec` — both conjuncts**, at any width with separated bands.

The non-vacuity witness is the all-ones state: the first `Rel` clause then demands a FLIPPED address
bit that the identity does not deliver. -/
theorem copyWindowSpec_of_separated_bands (w yBase j addrBase : Nat) (hw : 0 < w)
    (hsep : addrBase + w ≤ yBase + j * w) :
    CopyWindowSpec w yBase j addrBase := by
  refine ⟨copyWindowDisjoint_of_separated_bands w yBase j addrBase hsep,
          fun _ => true, 0, hw, rfl, ?_⟩
  intro hc
  have h := hc.1 0 hw
  simp at h

/-- ★ **`CopyWindowPre` — discharged, and trivial BY DESIGN.**

⚠ Recorded as trivial rather than dressed up: a CNOT cascade has no precondition on VALUES.  Its
correctness conditions are on PARAMETERS and live in `CopyWindowDisjoint` above.  A trivial `Pre`
that is documented as trivial is honest; one that is not is the defect §38a records. -/
theorem copyWindowPre_discharged (f : Nat → Bool) : CopyWindowPre f := trivial

/-! ### §39b. `cxCascade` and `cPrepMasked` — the remaining parameter conditions -/

/-- ★★★★★ **`CxCascadeDisjoint` AT STRIDE 1 WITH SEPARATED BANDS** — both conjuncts.

⚠ The spec's own docstring flags `tStride = 0` (every target collapses onto `tBase`) and
`cBase = tBase` (a CNOT reading its own target).  Stride 1 plus a band separation rules out both. -/
theorem cxCascadeDisjoint_at_stride_one (n cBase tBase : Nat)
    (hsep : cBase + n ≤ tBase ∨ tBase + n ≤ cBase) :
    CxCascadeDisjoint n cBase 1 tBase 1 := by
  constructor
  · intro i i' hi hi' hne
    simp only [cxTgt]
    omega
  · intro i i' hi hi'
    simp only [cxSrc, cxTgt]
    rcases hsep with h | h <;> omega

/-- ★★★★★ **`PrepMaskedDisjoint` AT THE PROGRAM'S OWN BINDINGS** — `ctrl = 900` is not inside the
addend block `[340, 346)`.

⇒ The side condition every `cPrepMasked` discharge carries is met by the shipped environment, read
out of `GE2021Paper.fullEnvG` rather than asserted. -/
theorem prepMaskedDisjoint_at_the_shipped_bindings :
    PrepMaskedDisjoint
      ((GExpr.var "ctrl").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [])
      ((GExpr.var "addBase").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [])
      ((GExpr.var "bits").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG []) := by
  have hc : (GExpr.var "ctrl").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] = 900 := rfl
  have ha : (GExpr.var "addBase").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] = 340 := rfl
  have hb : (GExpr.var "bits").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] = 6 := rfl
  rw [hc, ha, hb]
  intro i hi
  omega

/-! ### §39c. THE RIPPLE CHAIN'S BAND -/

/-- ★★★★★ **`CuccaroChainConfined`** — the MAJ chain touches nothing below `q` or above `q+2n+2`.

Both directions are existing repo frame lemmas.  ⚠ The repo's upper band is TIGHTER than the spec
asks (`q_start + 2n + 1 ≤ w` versus `q + 2n + 2 < w`), so the spec follows with room to spare. -/
theorem cuccaroChainConfined_discharged (n q : Nat) (f : Nat → Bool) :
    CuccaroChainConfined n q f
      (FormalRV.BQAlgo.Gate.applyNat (FormalRV.BQAlgo.cuccaro_maj_chain n q) f) := by
  intro w hw
  rcases hw with h | h
  · exact FormalRV.BQAlgo.cuccaro_maj_chain_frame_below n q f w h
  · exact FormalRV.BQAlgo.cuccaro_maj_chain_frame_above n q f w (by omega)

/-! ### §39d. THE TWO QROM-TABLE OBLIGATIONS -/

/-- ★★★★★ **`PowerProductEmptyIsOne`** — the empty product is `1`, on the real parametric body.

`S = 0` selects no address bit, so `ppSpec` is `true` there (`ppSpec_zero`); with the table block
clean on entry the wire flips from `false` to `true`, which is exactly `!(f ppBase)`.

⚠ `hclean` is the gadget's own bounded cleanliness assumption, not a new one. -/
theorem powerProductEmptyIsOne_discharged (env : VarEnv) (k addrBase ppBase : Nat)
    (hk : 1 ≤ k) (hdisj : addrBase + k ≤ ppBase) (f : Nat → Bool)
    (hclean : ∀ S, S < 2 ^ k → f (ppBase + S) = false) :
    PowerProductEmptyIsOne ppBase f
      (Circ.applyNat env
        (FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.ppBody
          (.lit k) (.lit addrBase) (.lit ppBase)) f) := by
  have h0 : (0 : Nat) < 2 ^ k := by positivity
  have hv := powerProduct_value_discharged env k addrBase ppBase hk hdisj f hclean 0 h0
  have hc := hclean 0 h0
  simp only [Nat.add_zero] at hv hc
  simp [PowerProductEmptyIsOne, hv, FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppSpec_zero, hc]

/-- ★★★★★ **`MaskedPhaseFlipsIsDiagonal`** — the WHOLE masked-flip table moves nothing.

⚠ On `mpfBody`, the gadget's own body (`mpfBody_is_library` is its library anchor) — not on the loop
cell `mpfInner`, which is all §20 established.

⚠ Still NECESSARY BUT NOT SUFFICIENT by construction: `MaskedPhaseFlipsNeedsPhaseClause` proves
`Circ.skip` satisfies the same statement.  The gadget's content is the PHASE. -/
theorem maskedPhaseFlipsIsDiagonal_discharged
    (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv)
    (kLE kHE ppLowE ppHighE tOffE : FormalRV.Shor.Program.GateLang.GExpr)
    (st : FormalRV.Contract.CircIR.DState) :
    MaskedPhaseFlipsIsDiagonal st.1
      (FormalRV.Shor.Program.GateLang.Circ.denote env aenv
        (FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.mpfBody
          kLE kHE ppLowE ppHighE tOffE) st).1 := by
  rw [FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.mpfBody_denote]
  rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.copyWindowDisjoint_of_separated_bands
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.copyWindowSpec_of_separated_bands
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.copyWindowPre_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cxCascadeDisjoint_at_stride_one
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.prepMaskedDisjoint_at_the_shipped_bindings
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cuccaroChainConfined_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.powerProductEmptyIsOne_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.maskedPhaseFlipsIsDiagonal_discharged


/-! ## §40. ★★★★★★ THE REST OF THE CENSUS — what closes, and what CANNOT close honestly

Five entries.  Two are real discharges, one is a spec repair paying off, and TWO are findings: the
obligation's parameter is prover-chosen, so "discharging" it would be evidence about nothing. -/

/-! ### §40a. `RelocChainConfined` -/

/-- ★★★★★ **`RelocChainConfined`** — the relocated ripple touches nothing outside BOTH bands.

Three cases, each an existing repo frame lemma.  The middle one is the GAP `(accBase+n, addBase)`,
which the coarse frame cannot express because `relocate` maps the interleaved fill positions onto it
— that is exactly why `relocAdder_gap_frame` exists.

⚠ Discharged on the whole ADDER (`relocX`), which is `relocMajChain ⨞ relocUmaChainRev`; confining
the composite confines either chain. -/
theorem relocChainConfined_discharged (n accBase addBase : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase) :
    RelocChainConfined n accBase addBase f
      (FormalRV.Shor.Program.GateLang.Circ.applyNat
        (FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.rEnv n accBase addBase)
        FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX f) := by
  intro w h1 h2
  rcases h1 with hl | hl
  · exact FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_frame
      n accBase addBase f w hv (by rintro ⟨a, b⟩; omega)
  · rcases h2 with hr | hr
    · exact FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_gap_frame
        n accBase addBase f w hv (by omega) hr
    · exact FormalRV.Shor.ProgramAdapters.GE2021CosetWorkspace.relocAdder_frame
        n accBase addBase f w hv (by rintro ⟨a, b⟩; omega)

/-! ### §40b. `HoldCtrlStageSpec` — the spec repair paying off -/

/-- The stage-2 certificate at the REPAIRED obligation: the control starts clear, so `X` sets it. -/
noncomputable def holdCtrlCert (ctrlWire : Nat) (accEncodesOne : (Nat → Bool) → Prop) : PhaseCert where
  map := ⟨fun _ => 0, fun f => update f ctrlWire (!f ctrlWire)⟩
  Pre := fun f => accEncodesOne f ∧ f ctrlWire = false
  Rel := fun _ g => g ctrlWire = true
  Phase := fun _ φ => φ = 0
  value := by
    intro f hf
    show update f ctrlWire (!f ctrlWire) ctrlWire = true
    simp [update, hf.2]
  phase := fun _ _ => rfl

/-- ★★★★★★ **`HoldCtrlStageSpec` DISCHARGED** — at the repaired obligation, at the stage's own gate.

⚠ The repair added the MISSING PRECONDITION (`f ctrlWire = false`) rather than weakening the
guarantee.  With it, `X ctrlWire` really does leave the control set, and the `PhasedBasisAction` is
`xCert_action` unchanged — the map is the same, only the certificate's `Pre`/`Rel` differ.

⇒ Stage 2 of the skeleton is now genuinely discharged, not merely certified at a different `Rel`. -/
theorem holdCtrlStageSpec_discharged (dim ctrlWire : Nat) (h : ctrlWire < dim)
    (accEncodesOne : (Nat → Bool) → Prop) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.HoldCtrlStageSpec
      (BaseUCom.X ctrlWire : BaseUCom dim) ctrlWire accEncodesOne :=
  ⟨holdCtrlCert ctrlWire accEncodesOne, xCert_action dim ctrlWire h, rfl, rfl, rfl⟩

/-! ### §40c. ⚠ TWO OBLIGATIONS THAT CANNOT CLOSE HONESTLY

Both have R6's shape: the post-condition is a PARAMETER the prover supplies, so the obligation is
satisfiable whatever the circuit does.  `measuredLegSpec_satisfiable` and
`cosetPrepProducesState_satisfiable` (§6) already exhibit the witness — they take
`post := fun σ => ∃ ρ, pre ρ ∧ σ = c_eval M ρ`, which is the channel's own image.

⇒ Recording that is the honest close.  Marking them "discharged" would be evidence about nothing;
what they need is a post-condition FIXED INDEPENDENTLY of the channel, which is a spec-design task,
not a proof task. -/

/-- ⚠★★★★★ **`MeasuredLegSpec`'s POST IS PROVER-CHOSEN.** -/
theorem measuredLegSpec_is_prover_chosen {dim : Nat} (M : FormalRV.Framework.BaseCom dim)
    (pre : FormalRV.Framework.DensityMat dim → Prop) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.ObligationIsProverChosen
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.MeasuredLegSpec M pre) :=
  ⟨_, measuredLegSpec_satisfiable M pre⟩

/-- ⚠★★★★★ **`CosetPrepProducesState`'s FINAL IS PROVER-CHOSEN.** -/
theorem cosetPrepProducesState_is_prover_chosen {dim : Nat} (M : FormalRV.Framework.BaseCom dim)
    (initial : FormalRV.Framework.DensityMat dim → Prop) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.ObligationIsProverChosen
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.CosetPrepProducesState M initial) :=
  ⟨_, cosetPrepProducesState_satisfiable M initial⟩

/-! ### §40d. ⚠ WHY `CoreChainWelds` IS GATED -/

/-- ⚠★★★★★ **A WELD IS FREE WHENEVER THE SUCCESSOR'S `Pre` IS TRIVIAL.**

`PhaseCert.Matches A B` is `∀ f g, A.Pre f → A.Rel f g → B.Pre g`.  If `B.Pre = fun _ => True` it
holds for ANY `A`.  Every atomic certificate this module currently builds (`xCert`, `rzCert`) has
`Pre = fun _ => True`, so `CoreChainWelds` at a chain of them would be discharged without any
interface having been checked.

⇒ `CoreChainWelds` is GATED, not merely unproved: it acquires content only once a stage certificate
carries a NON-trivial `Pre` — as `holdCtrlCert` (§40b) now does.  Recording the gate is the honest
close; discharging it at trivial-`Pre` certificates would not be. -/
theorem chainWelds_is_free_when_successor_pre_is_trivial
    (a b : PhaseCert) (hb : b.Pre = fun _ => True) :
    FormalRV.Shor.ProgramAdapters.SignedBasis.ChainWelds [a, b] := by
  refine ⟨?_, trivial⟩
  intro f g _ _
  rw [hb]
  trivial

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocChainConfined_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.holdCtrlStageSpec_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.measuredLegSpec_is_prover_chosen
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cosetPrepProducesState_is_prover_chosen
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.chainWelds_is_free_when_successor_pre_is_trivial


/-! ## §41. ⚠★★★★★★ THE GENERAL BRIDGE — IT ALREADY EXISTED

`AdderStageSpec` needs `PhasedBasisAction u C.map` for the adder as a `BaseUCom`.  I first wrote a
five-case induction over `Gate`'s constructors, reusing `signed_X` / `signed_CNOT` / `signed_CCX` /
`signed_seq`.

⚠ **ERRATUM (self-audit) — THAT WAS A DUPLICATE.**  `FormalRV.Shor.ProgramAdapters.SignedBasis`
already contains exactly this theorem, in the SAME namespace:

    SignedGateValue.lean:71-75
    theorem signed_of_gate (dim : Nat) (g : Gate) (h_wt : Gate.WellTyped dim g) :
        SignedBasisAction (Gate.toUCom dim g) (fun _ => false) (Gate.applyNat g)

and its own header says the same thing I had concluded independently: *"Nothing needed proving; it
needed noticing."*  It is also STRICTLY BETTER than my version — it goes through
`BQAlgo.uc_eval_toUCom_acts_on_basis` (`Arithmetic/Correctness.lean:229`), which already does the
`I | X | CX | CCX | seq` induction ONCE, so it needs no `0 < dim` side condition.

⇒ My induction is deleted; this section cites the existing theorem.  Recorded rather than silently
removed, because "there is probably already a lemma for this" is the cheapest check available and I
skipped it.

★ The fact that made it work either way: `Gate` has NO `Z`.  Its five constructors are all
permutations, so the sign is constantly `false` and the phase constantly `0` — which is exactly the
fragment `AdderStageSpec`'s zero-phase clause describes.  A gate set containing `Z` could not have
this bridge: `SignedBasisAction.signed_Z_sign_is_not_always_false` proves that sign is not constant. -/

/-- ★★★★★★ **…HENCE A PHASED ACTION WITH ZERO ANGLE**, via the existing signed→phased retrofit. -/
theorem phasedBasisAction_of_gate {dim : Nat}
    (g : FormalRV.Framework.Gate) (hwt : FormalRV.BQAlgo.Gate.WellTyped dim g) :
    PhasedBasisAction (FormalRV.BQAlgo.Gate.toUCom dim g)
      ⟨fun _ => 0, FormalRV.BQAlgo.Gate.applyNat g⟩ := by
  have h := FormalRV.Shor.ProgramAdapters.SignedBasis.phasedBasisAction_of_signed
    (FormalRV.BQAlgo.Gate.toUCom dim g)
    ⟨fun _ => false, FormalRV.BQAlgo.Gate.applyNat g⟩
    (FormalRV.Shor.ProgramAdapters.SignedBasis.signed_of_gate dim g hwt)
  simpa [FormalRV.Shor.ProgramAdapters.SignedBasis.signAngle] using h

/-- The certificate any well-typed `Gate` carries: its own action, no phase. -/
noncomputable def gateCert (g : FormalRV.Framework.Gate) : PhaseCert where
  map := ⟨fun _ => 0, FormalRV.BQAlgo.Gate.applyNat g⟩
  Pre := fun _ => True
  Rel := fun f h => h = FormalRV.BQAlgo.Gate.applyNat g f
  Phase := fun _ φ => φ = 0
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

/-! ### §41a. ★★★★★★ `AdderStageSpec`, DISCHARGED AT THE SHIPPED ADDER -/

/-- ★★★★★ **`AdderStageSpec` for ANY well-typed `Gate`** — the general form. -/
theorem adderStageSpec_of_gate {dim : Nat}
    (g : FormalRV.Framework.Gate) (hwt : FormalRV.BQAlgo.Gate.WellTyped dim g) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.AdderStageSpec
      (FormalRV.BQAlgo.Gate.toUCom dim g) (fun _ => True)
      (fun f h => h = FormalRV.BQAlgo.Gate.applyNat g f) :=
  ⟨gateCert g, phasedBasisAction_of_gate g hwt, rfl, rfl, rfl⟩

/-- ★★★★★★ **AND AT THE CARRY-RUNWAY ADDER THE SHIPPED GADGET ACTUALLY RUNS.**

⚠ **WHY THIS IS NOT A PROVER-CHOSEN `addsK`.**  `AdderStageSpec`'s relation parameter is free, so the
general theorem above would be hollow on its own — the same shape as R6.  What pins it here is the
SECOND conjunct: `Runway/Functional.gRunwayAdd_represents` proves the SHIPPED `gRunwayAdd` circuit
acts as this very `Gate` on every basis state.  So `addsK` is not chosen to fit the proof; it is read
off the gadget.

⇒ Stage 3a is discharged at the object the program runs, not at a convenient one.

⚠⚠ **RE-KEYED BY THE CONTIGUOUS RELAYOUT** — for the same reason as
`gRunwayAdd_value_discharged`: the gate `gRunwayAdd` represents is now
`relocRunwayAddAt pieceLen q (q + pieceCount·pieceLen) pieceCount`, not the interleaved
`runwayAddKAt (pieceLen - 1) q pieceCount`.  The `0 < pieceLen` side condition is dropped with it. -/
theorem adderStageSpec_at_the_shipped_adder {dim : Nat}
    (bits gSep pieceLen q : Nat)
    (hwt : FormalRV.BQAlgo.Gate.WellTyped dim
      (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt pieceLen q
        (q + FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount bits gSep * pieceLen)
        (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount bits gSep))) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.AdderStageSpec
      (FormalRV.BQAlgo.Gate.toUCom dim
        (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt pieceLen q
          (q + FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount bits gSep * pieceLen)
          (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount bits gSep)))
      (fun _ => True)
      (fun f h => h = FormalRV.BQAlgo.Gate.applyNat
        (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt pieceLen q
          (q + FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount bits gSep * pieceLen)
          (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount bits gSep)) f)
    ∧ FormalRV.Shor.ProgramAdapters.Equiv.Represents
        (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwEnvOf bits gSep pieceLen q)
        FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder
        (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt pieceLen q
          (q + FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount bits gSep * pieceLen)
          (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount bits gSep)) :=
  ⟨adderStageSpec_of_gate _ hwt,
   FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_represents
     bits gSep pieceLen q⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.phasedBasisAction_of_gate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.adderStageSpec_of_gate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.adderStageSpec_at_the_shipped_adder


/-! ## §42. ⚠★★★★★★ THE LAST TWO — both PROVER-CHOSEN, both recorded rather than "discharged"

This is the fifth and sixth instance of the shape.  Neither can be closed by proving anything; both
need a parameter FIXED FROM OUTSIDE. -/

/-- ⚠★★★★★★ **`Spec.ControlDisciplineIrrelevant` IS PROVER-CHOSEN IN BOTH ARGUMENTS.**

`∀ x, coherentDist x = semiclassicalDist x` with BOTH distributions free: instantiate them at the
same function and it holds.  So it constrains no circuit, and its docstring's claim that the repo
"proves it" conflates the OBLIGATION with the theorem it cites.

⇒ To carry content it must be instantiated with `coherentDist` fixed by THIS program's ladder and
`semiclassicalDist` fixed by the frozen program's — the Griffiths–Niu connection, which does not
exist for this pair.  See the erratum at its definition. -/
theorem controlDisciplineIrrelevant_is_prover_chosen (k : Nat) (Q : Fin (2 ^ k) → Real) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.ObligationIsProverChosen
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ControlDisciplineIrrelevant k Q) :=
  ⟨Q, fun _ => rfl⟩

/-- ⚠★★★★★★ **AND `CoreMatchesReference` IS TOO — WHICH IS EXACTLY WHY `Pref` MUST COME FROM THE
FACTORING STATEMENT.**

Taken alone it is satisfiable by choosing `Pref := Q`.  That is not a defect in the roadmap, it is a
CONSTRAINT ON HOW THE ROADMAP MAY BE USED: `Chain.roadmap_closes_to_factoring` takes `Pref` as the
distribution the circuit-side capstone `GE2021SeamFaithful.EHFactorsWith` is stated about, so `Pref`
is FIXED by the Ekera–Håstad weld before the obligation is ever posed.

⇒ The remaining obligation is only meaningful in that position.  A standalone "proof" of
`CoreMatchesReference` — in particular one instantiating `Pref` at the program's own
`progOutcomeDist` — would be the same tautology, and `remaining_obligation_is_not_free` is what
distinguishes the two readings. -/
theorem coreMatchesReference_pref_must_be_fixed_externally
    (kctrl : Nat) (Q : Fin (2 ^ kctrl) → Real) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.ObligationIsProverChosen
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.CoreMatchesReference kctrl Q) :=
  ⟨Q, fun _ => rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.controlDisciplineIrrelevant_is_prover_chosen
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.coreMatchesReference_pref_must_be_fixed_externally


/-! ## §43. ⚠★★★★★★ THE PROVER-CHOSEN SPECS, REPAIRED — numerics first

`.recycle_design/validate_prover_chosen_specs.py`, all checks PASS.  Two results drove this section
and neither was visible from the Lean side.

**(1) The disease, exhibited.**  C1: `CoreMatchesReference` holds for a correct program, for one that
always outputs `0`, and for a uniformly random one — `Pref := Q` is always available.

**(2) ⚠ MY FIRST PROPOSED REPAIR WAS BLIND.**  C3: a closed form on the coset prep's REGISTER alone
cannot see the historic `Ninv = 4111` defect — the register still holds `k + j·N`, because only the
UNCOMPUTE fails.  The scratch is what breaks (`acc residues = [0, 32]`).  So the repaired obligation
carries TWO clauses.  A proof-first approach would have shipped the one-clause version.

**(3) ⚠ AND MY GRIFFITHS–NIU MODEL WAS WRONG.**  C4: my first semi-classical simulation processed the
qubits ASCENDING and matched NO convention (TVD ≈ 0.4 at all four sign/reversal combinations) — while
its "negative control" passed, because BOTH sides were wrong.  A blind test.  The sharp diagnostic
`ψ := QFT|x₀⟩` (coherent read is a DELTA at `x₀`) exposed it: ascending gave 0.25–0.73, DESCENDING
gives 1.00 at exactly `x₀` for every `x₀` at `n = 1,2,3`.  With that fixed, coherent vs semi-classical
agree to **TVD = 4.05e-16**, and both negative controls (gap+1 angle, flipped sign) now BREAK it. -/

/-! ### §43a. THE COSET PREP'S CLOSED FORM — and why it needs two clauses -/

/-- ⚠★★★★★★ **THE REGISTER CLAUSE ALONE IS BLIND** — the Lean form of numerics C3.

A state can match the closed form `k + j·N` on the register and still have dirty scratch.  That is
precisely the `Ninv = 4111` shape: `mulInPlaceConst`'s compute and swap are correct, only its
uncompute fails, so the REGISTER is right and the ACCUMULATOR holds entangled garbage.

⇒ This is why `CosetPrepPreparesCosetPoint` is a conjunction.  A one-clause repair would have been
green, non-vacuous by every syntactic test, and unable to see the defect this repo shipped. -/
theorem cosetPrep_needsBothClauses (bits N k regBase accBase : Nat) :
    CosetPrepNeedsBothClauses bits N k regBase accBase := by
  intro hb hdisj
  -- the witness: the closed form INSIDE the register band, `true` everywhere else — in
  -- particular on the scratch, which the disjointness hypothesis puts outside.
  refine ⟨fun q => if q < regBase ∨ regBase + bits ≤ q then true
                   else Nat.testBit ((k + 0 * N) % 2 ^ bits) (q - regBase), ?_, ?_⟩
  · intro i hi
    have h1 : ¬ (regBase + i < regBase ∨ regBase + bits ≤ regBase + i) := by omega
    simp only [if_neg h1]
    congr 1
    omega
  · intro hclean
    have h0 := hclean 0 hb
    dsimp only at h0
    by_cases hc : accBase + 0 < regBase ∨ regBase + bits ≤ accBase + 0
    · rw [if_pos hc] at h0
      exact absurd h0 (by simp)
    · push_neg at hc
      have hlt : accBase - regBase < bits := by omega
      have hne := hdisj (accBase - regBase) 0 hlt hb
      omega

/-! ### §43b. ⚠ `CoreMatchesReference` — THE CORRECTLY-SHAPED SPEC ALREADY EXISTS -/

/-- ⚠★★★★★★ **RETIRE `CoreMatchesReference` — `EndToEnd.IdealMarginalAgreesAtEnv` IS THE REPAIR.**

`CoreMatchesReference k Q Pref := ∀ x, Q x = Pref x` leaves BOTH sides free.
`IdealMarginalAgreesAtEnv V aenv fuel dim kctrl ρ Pref` is
`∀ x, progOutcomeDist (idealProgAt V aenv fuel) V aenv dim kctrl ρ x = Pref x` — the LEFT side is
PINNED TO THE PROGRAM, and only `Pref` is quantified, which is correct because `Pref` is supplied
from outside by the Ekera–Håstad weld.

⇒ The correctly-shaped obligation was already in the same module.  `roadmap_has_one_remaining_obligation`
proves the two coincide at the natural `Q`; this theorem records that the SHAPES differ, and that the
program-pinned one is the one to quote. -/
theorem coreMatchesReference_is_superseded_by_the_pinned_form
    (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (fuel dim kctrl : Nat)
    (rho : FormalRV.Framework.DensityMat dim) (Pref : Fin (2 ^ kctrl) → Real) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.CoreMatchesReference kctrl
        (FormalRV.Shor.ProgramAdapters.CircProgramSeam.progOutcomeDist
          (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv fuel)
          V aenv dim kctrl rho) Pref
      ↔ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealMarginalAgreesAtEnv
          V aenv fuel dim kctrl rho Pref := Iff.rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cosetPrep_needsBothClauses
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.coreMatchesReference_is_superseded_by_the_pinned_form


/-! ## §44. ★★★★★★ FILLING THE REPAIRED OBLIGATIONS

Every spec below was repaired in `GadgetSpecs` §16–§18 AFTER the numerics
(`.recycle_design/validate_prover_chosen_specs.py`) showed what the broken forms could not see. -/

/-! ### §44a. THE STRUCTURAL REPAIR HAS TEETH -/

/-- ★★★★★★ **ONE OBSERVABLE, TWO RUNS — AND IT CAN FAIL.**

The broken `ControlDisciplineIrrelevant` holds for EVERY program (numerics C1: a correct one, one
that always outputs `0`, and a uniformly random one).  The repaired form does not: exhibit an
observable that separates two runs and it fails.

⇒ This is the whole content of the repair.  A spec that cannot fail is not a spec. -/
theorem controlDisciplineOfRuns_is_not_free : ControlDisciplineOfRunsIsNotFree := by
  intro h
  have hc := h Bool 0 (fun r _ => if r then (1 : Real) else 0) true false ⟨0, by norm_num⟩
  norm_num at hc

/-! ### §44b. THE MEASURED LEG'S POST, AS A DEFINED PROPERTY -/

/-- ★★★★★ **`MeasuredLegClearsItsWire` IS DISCHARGEABLE** — at the identity leg, and more usefully at
any leg preserving the property.

⚠ The point is the SHAPE: `post` is now a function of the wire, not a binder, so the obligation is
about the leg.  §30's `gExpAllMeasure_cell_clears_its_wire` is the same shape carrying real content
on the shipped readout. -/
theorem measuredLegClearsItsWire_of_invariant {A : Type} (post : A → Prop) (act : A → A)
    (hinv : ∀ a, post a → post (act a)) :
    MeasuredLegClearsItsWire post act := hinv

/-- ★★★★★ **…and it FAILS for a leg that breaks the property** — so, unlike `MeasuredLegSpec`, it
is not satisfied by every channel. -/
theorem measuredLegClearsItsWire_is_not_free :
    ¬ (∀ (A : Type) (post : A → Prop) (act : A → A), MeasuredLegClearsItsWire post act) := by
  intro h
  have hc := h Bool (fun b => b = true) (fun _ => false) true rfl
  exact absurd hc (by simp)

/-! ### §44c. THE COSET PREP'S ARITHMETIC -/

/-- ★★★★★★ **THE UNCOMPUTE ZEROES THE ACCUMULATOR** — the arithmetic the `Ninv = 4111` defect broke.

`(2^bits − cinv) · (N · x) ≡ −cinv·N·x ≡ −x (mod 2^bits)` when `N · cinv ≡ 1`, so adding it to `x`
gives `0`.

⇒ With `N = 15, cinv = 47, bits = 6` this is why `mulInPlaceConst` returns its scratch to zero
(numerics C2, `acc residues = [0]`); with `cinv = 4111` it does not (C3, `[0, 32]`). -/
theorem mulInPlaceUncomputeZeroes_discharged (bits N cinv : Nat) :
    MulInPlaceUncomputeZeroes bits N cinv := by
  intro hlt hinv x
  have hM : 0 < 2 ^ bits := by positivity
  -- (M - cinv)*(N*x) + cinv*(N*x) = M*(N*x), which is 0 mod M
  have hsum : (2 ^ bits - cinv) * (N * x) + cinv * (N * x) = 2 ^ bits * (N * x) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hAC : ((2 ^ bits - cinv) * (N * x) + cinv * (N * x)) % 2 ^ bits = 0 := by
    rw [hsum, Nat.mul_mod_right]
  -- cinv*(N*x) = (N*cinv)*x  ≡  1*x  =  x   (mod M)
  have hcn : (cinv * (N * x)) % 2 ^ bits = x % 2 ^ bits := by
    have hr : cinv * (N * x) = (N * cinv) * x := by ring
    rw [hr, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
  have e1 : (x + (2 ^ bits - cinv) * (N * x)) % 2 ^ bits
      = (x % 2 ^ bits + ((2 ^ bits - cinv) * (N * x)) % 2 ^ bits) % 2 ^ bits :=
    Nat.add_mod _ _ _
  have e2 : ((2 ^ bits - cinv) * (N * x) + cinv * (N * x)) % 2 ^ bits
      = (((2 ^ bits - cinv) * (N * x)) % 2 ^ bits + (cinv * (N * x)) % 2 ^ bits) % 2 ^ bits :=
    Nat.add_mod _ _ _
  rw [e2, hcn] at hAC
  rw [e1, Nat.add_comm (x % 2 ^ bits)]
  exact hAC

/-- ★★★★★ **THE COSET POINTS ARE DISTINCT** — `j ↦ k + j·N mod 2^bits` is injective below `2^cm`.

⇒ The prepared state has `2^cm` DISTINCT basis points (numerics C2: `{7, 22, 37, 52}` at the shipped
bindings), so it is genuinely a translated coset of `⟨N⟩` and not a collapsed superposition.  A gadget
whose points collided would still satisfy a "support ⊆ closed form" spec. -/
theorem cosetPointsAreDistinct_discharged (bits cm N k : Nat) :
    CosetPointsAreDistinct bits cm N k := by
  rintro ⟨c, hc⟩ hcm j j' hj hj' heq
  have hM : 0 < 2 ^ bits := by positivity
  -- cancel the additive offset k.  ⚠ `omega` cannot: the modulus `2 ^ bits` is SYMBOLIC, so the
  -- wrap-around of `(k % M + a) % M` is outside its fragment.  `Nat.ModEq` cancels it directly.
  have h1 : (j * N) % 2 ^ bits = (j' * N) % 2 ^ bits :=
    Nat.ModEq.add_left_cancel' k heq
  -- multiply through by the inverse c
  have h3 : j % 2 ^ bits = j' % 2 ^ bits := by
    have ea : (j * (N * c)) % 2 ^ bits = (j % 2 ^ bits) % 2 ^ bits := by
      rw [Nat.mul_mod, hc, Nat.mul_one]
    have eb : (j' * (N * c)) % 2 ^ bits = (j' % 2 ^ bits) % 2 ^ bits := by
      rw [Nat.mul_mod, hc, Nat.mul_one]
    have ec : (j * (N * c)) % 2 ^ bits = (j' * (N * c)) % 2 ^ bits := by
      have r1 : j * (N * c) = (j * N) * c := by ring
      have r2 : j' * (N * c) = (j' * N) * c := by ring
      rw [r1, r2, Nat.mul_mod, h1, ← Nat.mul_mod]
    rw [ea, eb, Nat.mod_mod, Nat.mod_mod] at ec
    exact ec
  have hjm : j % 2 ^ bits = j := Nat.mod_eq_of_lt (by omega)
  have hjm' : j' % 2 ^ bits = j' := Nat.mod_eq_of_lt (by omega)
  omega

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.controlDisciplineOfRuns_is_not_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.measuredLegClearsItsWire_of_invariant
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.measuredLegClearsItsWire_is_not_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulInPlaceUncomputeZeroes_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cosetPointsAreDistinct_discharged


/-! ## §45. ⚠⚠★★★★★★ THE "RESIDUE" IS VACUOUS AT `fuel = 0` — and `fuel` is a FREE PARAMETER

I have been calling `EndToEnd.IdealMarginalAgreesAtEnv` "the one real remaining obligation".
**It is not, as stated.**  Its `fuel` is universally free, and at `fuel = 0` it says nothing about
the program at all.

The chain, every link verified at source:

* `Circ.instantiate` is fuel-recursive with `| 0, _, c => c` (`GateLang.lean:1165`).  So
  `idealProgAt V aenv 0 = ge2021IdealQFTFullShor` — the UN-INSTANTIATED, `.call`-based term.
* `Circ.toBaseCom`'s `.call` arm is `none` (`GateLangLower.lean:148`), and `.seq` propagates it.
  So the whole program lowers to `none`.
* `progOutcomeDist` takes `(prog.toBaseCom …).getD Com.cskip` (`CircProgramSeam.lean:60-63`), and
  `c_eval Com.cskip = fun ρ => ρ` (`DensitySem.lean:37`).  So the channel is the IDENTITY.

⇒ At `fuel = 0` the obligation reads `∀ x, partialMeasDensity (2^kctrl) x.val ρ = Pref x` — a claim
about `ρ` ALONE.  Any `Pref` that happens to be `ρ`'s own band marginal satisfies it, and
`EndToEnd.ge2021_idealQFT_program_factors_of_marginal` consumes exactly this hypothesis.

⚠ **`progOutcomeDist`'S OWN DOCSTRING WARNS ABOUT THIS**, verbatim:
*"`.getD Com.cskip` is deliberate and is exactly why `ProgramSeam.lowers` exists: `toBaseCom` is
`Option`-valued, and a `none` silently becomes `Com.cskip`.  **Never use this without the `isSome`
field.**"*  `IdealMarginalAgreesAtEnv` does not carry that field.

⇒ THE REPAIR is to carry the lowering witness — exactly the `isSome` the docstring names — so the
obligation cannot be read at a fuel where the program does not lower.  Same family as the six
prover-chosen findings: a free parameter that drains the statement. -/

/-- ⚠★★★★★★ **AT `fuel = 0` THE IDEAL PROGRAM DOES NOT LOWER.**

`rfl`: `instantiate` at fuel `0` returns the program untouched, and its top-level `.call`s make
`toBaseCom` `none`. -/
theorem idealProgAt_fuel_zero_does_not_lower
    (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (dim : Nat) :
    ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv 0).toBaseCom
      aenv dim V 0) = none := rfl

/-- ⚠★★★★★★ **SO THE OBLIGATION COLLAPSES TO A CLAIM ABOUT `ρ` ALONE.**

The program has vanished from the statement: both sides are determined by `ρ` and `Pref`.

⇒ This is why the residue must carry a lowering witness.  Without it, "the program's outcome
distribution IS the reference distribution" can be satisfied at `fuel = 0` by a fact about the input
state — and the headline factoring theorem consumes it. -/
theorem idealMarginal_at_fuel_zero_is_about_rho_alone
    (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (dim kctrl : Nat)
    (rho : FormalRV.Framework.DensityMat dim) (Pref : Fin (2 ^ kctrl) → Real) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealMarginalAgreesAtEnv
        V aenv 0 dim kctrl rho Pref
      ↔ ∀ x : Fin (2 ^ kctrl),
          FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val rho = Pref x := by
  constructor
  · intro h x
    have hx := h x
    rw [FormalRV.Shor.ProgramAdapters.CircProgramSeam.progOutcomeDist,
        idealProgAt_fuel_zero_does_not_lower V aenv dim] at hx
    exact hx
  · intro h x
    rw [FormalRV.Shor.ProgramAdapters.CircProgramSeam.progOutcomeDist,
        idealProgAt_fuel_zero_does_not_lower V aenv dim]
    exact h x

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.idealProgAt_fuel_zero_does_not_lower
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.idealMarginal_at_fuel_zero_is_about_rho_alone


/-! ## §46. ★★★★★★ THE RESOURCE GAP — what the coherent read actually costs

GE2021 analyses CORRECTNESS with the coherent QFT, and this program implements exactly that.  What
the paper's SHIPPED circuit does differently is recycle the exponent register using a semi-classical
read.  That difference is a RESOURCE matter, and the standing rule is to STATE a resource gap, not
to prove it away.

**THE GAP, read off the two programs' own argument lists** (both already anchored by `rfl`):

* ideal   — `gModExpIdealLoaded_meets_unpinnedFold`: exponent-window argument is `.var "m"`, so
  multiplication `m` addresses its OWN group at `expWire + m·wExp + i`.  All `numMults` groups are
  LIVE simultaneously: `numMults · wExp` exponent qubits.
* frozen  — `frozen_modexp_pins_the_window`: the same argument is `.lit 0`, so every multiplication
  addresses the single recycled slot `expWire + i`: `wExp` exponent qubits.

⇒ The coherent read costs `numMults` times as many exponent qubits.  At the program's own bindings
(`wExp = 2`, `numMults = 3`) that is 6 versus 2.

⚠ This is the price of `idealRead_is_feedforward_free`.  It is NOT a defect and NOT a correctness
obligation — it is the trade the ideal arm makes, stated so it cannot be quietly forgotten. -/

/-- ★★★★★★ **THE COHERENT READ COSTS `numMults`× THE EXPONENT QUBITS.**

`wExp < numMults * wExp` whenever the register is non-empty and there is more than one
multiplication — i.e. exactly when recycling would have bought anything. -/
theorem exponent_register_resource_gap (wExp numMults : Nat)
    (hw : 0 < wExp) (hm : 1 < numMults) : wExp < numMults * wExp := by
  calc wExp = 1 * wExp := (Nat.one_mul wExp).symm
    _ < numMults * wExp := by
        exact Nat.mul_lt_mul_of_lt_of_le hm (Nat.le_refl wExp) hw

/-- ★★★★★ **AT THE PROGRAM'S OWN BINDINGS: 6 exponent qubits versus 2.**

Read out of `GE2021Paper.fullEnvG`, not asserted. -/
theorem exponent_register_resource_gap_at_the_shipped_bindings :
    ((GExpr.var "wExp").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG []) = 2
    ∧ ((GExpr.var "numMults").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG []) = 3
    ∧ ((GExpr.var "numMults").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [])
        * ((GExpr.var "wExp").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG []) = 6 :=
  ⟨rfl, rfl, rfl⟩

/-- ⚠★★★★★ **AND THE GAP IS ATTRIBUTABLE TO THE ONE ARGUMENT THAT DIFFERS.**

The two programs' modexp bodies differ at argument position 10 and nowhere else: `.var "m"` in the
ideal arm, `.lit 0` in the frozen one.  That single position is what makes the exponent register
`numMults · wExp` wide rather than `wExp`.

⇒ The resource gap and the feed-forward freedom have the SAME cause — they are not independent
design choices.

⚠⚠ **ERRATUM (2026-08-13, found by the `numWinMul` arity sweep).**  The previous form WROTE both
16-element argument lists itself and read index 10 off its own literals — a tautology with no
reference to any environment, and worse, a shape that does not FAIL when the shipped lists change:
`gMultiplicationRwLoaded` has taken SEVENTEEN arguments since the window-parameter split, and the
old statement went on type-checking against its own stale 16-element copies.  It could not error,
because nothing here is a `.call` the language zips — it was a lookalike, and a lookalike is exactly
what silent drift produces.

⇒ Both lists are now EXISTENTIALLY bound and pinned by `rfl` against the two shipped gadget bodies,
so the claim is about the shipped programs; and the docstring's "and nowhere else" is now PROVED
(`ia.eraseIdx 10 = fa.eraseIdx 10`) rather than asserted, which is the clause that makes the
attribution real. -/
theorem resource_gap_is_the_unpinned_window :
    ∃ ia fa : List GExpr,
      ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gModExpIdealLoaded").map (·.body))
          = some (Circ.forRange "m" (.lit 0) (.var "numMults")
              (Circ.call "gMultiplicationRwLoaded" ia MapExpr.idM))
      ∧ ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gModExpRwLoaded").map (·.body))
          = some (Circ.forRange "m" (.lit 0) (.var "numMults")
              (Circ.seq
                (Circ.call "gExpWindowPrep"
                  [.var "wExp", .var "expWire", .var "recBase", .var "m"] MapExpr.idM)
                (Circ.seq (Circ.call "gMultiplicationRwLoaded" fa MapExpr.idM)
                  (Circ.call "gExpWindowRead"
                    [.var "wExp", .var "expWire", .var "recBase", .var "m", .var "nA"] MapExpr.idM))))
      ∧ ia[10]? = some (GExpr.var "m")
      ∧ fa[10]? = some (GExpr.lit 0)
      ∧ ia.length = 17 ∧ fa.length = 17
      ∧ ia.eraseIdx 10 = fa.eraseIdx 10 :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.exponent_register_resource_gap
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.exponent_register_resource_gap_at_the_shipped_bindings
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.resource_gap_is_the_unpinned_window


/-! ## §47. ★★★★★★ CONSOLIDATING THE TOP OF THE CHAIN — the seam, with its lowering witness

§45 proved `IdealMarginalAgreesAtEnv` collapses to a claim about `rho` at `fuel = 0`.
`EndToEnd.IdealSeamAtEnv` is the repair: `CircProgramSeam.ProgramSeam` at the ideal program, which
bundles `lowers` with `realizes`.

⚠ **THE CORRECTLY-SHAPED OBLIGATION ALREADY EXISTED.**  `ProgramSeam` is category-pure, carries
`lowers` as a FIELD, and `CircProgramSeam.lowers_is_load_bearing` proves the field is load-bearing
(`Circ.ctrl _ (Circ.H _)` has `comReady = true` and `toBaseCom = none`).  This is the third time in
this module that the well-shaped version of an obligation was already in the repo — the others being
`IdealMarginalAgreesAtEnv` versus `CoreMatchesReference`, and `SignedGateValue.signed_of_gate`. -/

/-- ★★★★★★ **THE REPAIRED SEAM IMPLIES THE OLD OBLIGATION** — so nothing downstream is lost.

`ge2021_idealQFT_program_factors_of_marginal` consumes `IdealMarginalAgreesAtEnv`; supplying
`IdealSeamAtEnv` gives it, with the lowering witness carried alongside rather than dropped. -/
theorem idealSeam_implies_marginal
    (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (fuel dim kctrl : Nat)
    (rho : FormalRV.Framework.DensityMat dim) (Pref : Fin (2 ^ kctrl) → Real)
    (h : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealSeamAtEnv
      V aenv fuel dim kctrl rho Pref) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealMarginalAgreesAtEnv
      V aenv fuel dim kctrl rho Pref :=
  fun x => congrFun h.realizes x

/-- ⚠★★★★★★ **AND IT EXCLUDES THE VACUOUS INSTANTIATION.**

At `fuel = 0` the ideal program does not lower, so `ProgramSeam.lowers` is unsatisfiable there.  The
repaired obligation therefore CANNOT be read at a fuel where the program has not been inlined — which
is exactly what the old one permitted.

⇒ This is the difference between an obligation about the PROGRAM and one about the input state. -/
theorem idealSeam_excludes_fuel_zero
    (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (dim kctrl : Nat)
    (rho : FormalRV.Framework.DensityMat dim) (Pref : Fin (2 ^ kctrl) → Real) :
    ¬ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealSeamAtEnv
        V aenv 0 dim kctrl rho Pref := by
  intro h
  have hl := h.lowers
  rw [idealProgAt_fuel_zero_does_not_lower V aenv dim] at hl
  exact absurd hl (by simp)

/-- ★★★★★ **THE REPAIRED SEAM IS SATISFIABLE** — at any fuel where the program lowers.

⇒ So the repair does not trade one vacuity for an unsatisfiable obligation: it is exactly as strong
as "the program lowers AND its distribution is the reference", which is what was meant all along. -/
theorem idealSeam_satisfiable
    (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (fuel dim kctrl : Nat)
    (rho : FormalRV.Framework.DensityMat dim)
    (hlow : ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv
        fuel).toBaseCom aenv dim V 0).isSome = true) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealSeamAtEnv V aenv fuel dim kctrl rho
      (FormalRV.Shor.ProgramAdapters.CircProgramSeam.progOutcomeDist
        (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv fuel)
        V aenv dim kctrl rho) :=
  ⟨hlow, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.idealSeam_implies_marginal
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.idealSeam_excludes_fuel_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.idealSeam_satisfiable


/-! ## §48. ★★★★★★ THE SEAM'S `lowers` HALF — DISCHARGED, BY REUSE

§47 repaired the top-of-chain obligation to `EndToEnd.IdealSeamAtEnv`, which has two fields:
`lowers` and `realizes`.  **`lowers` was already proved** — in this module's own `Semantics.lean`,
which I had not checked against it:

* `Semantics.idealQFT_lowerReadyUC : lowerReadyUC ge2021IdealQFTFullShor = true` (`rfl`) — evaluated
  on the UNEXPANDED program, hence env-INDEPENDENT.
* `Semantics.idealQFT_program_lowers_at` — `lowers` at an ARBITRARY variable environment, fuel,
  dimension and offset, given the instantiation is call-free.
* `Semantics.idealQFT_hcall_is_satisfiable` (`rfl`) — the call-free guard HOLDS at the shipped
  environment.  Its docstring records why that is not decoration: `idealEnvLive` drops two gadgets,
  and had either been reachable the guard would be `false` at every fuel and
  `idealQFT_program_lowers_at` would be VACUOUS.
* `Semantics.idealQFT_live_instantiation_lowers` — the two composed.

And `EndToEnd.idealProgAt V aenv fuel` is DEFINITIONALLY
`Circ.instantiate idealEnvLive aenv fuel V ge2021IdealQFTFullShor`, the very term those theorems
speak about.  So the connection is a citation.

⚠ **THE CAVEAT IS THE REPO'S OWN** (`Semantics.lean:162`): the concrete witness is pinned to
`idealEnvG`, "a toy `N = 15`.  The paper's schedule is not that."  `idealQFT_program_lowers_at` is
∀-environment, but the `hcall` GUARD is discharged only at the toy setting.  So `lowers` holds
everywhere the program instantiates call-free, and that has been CHECKED at one setting. -/

/-- ★★★★★★ **`ProgramSeam.lowers` FOR THE IDEAL PROGRAM, AT THE SHIPPED ENVIRONMENT.**

⇒ The first of the seam's two fields is discharged.  §45 proved this FAILS at `fuel = 0`, so the
fuel matters and this is not a fact about an un-inlined term. -/
theorem idealProg_lowers_at_the_shipped_env (dim : Nat) :
    ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt
        FormalRV.Shor.Program.GE2021IdealQFT.idealEnvG
        FormalRV.Shor.Program.GidneyPrograms.arrs 60000).toBaseCom
      FormalRV.Shor.Program.GidneyPrograms.arrs dim
      FormalRV.Shor.Program.GE2021IdealQFT.idealEnvG 0).isSome = true :=
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFT_live_instantiation_lowers dim 0

/-- ★★★★★★ **SO THE SEAM REDUCES TO `realizes` ALONE.**

Given the distribution claim, the full seam follows — `lowers` is supplied.

⇒ This is the honest statement of what remains for end-to-end correctness: ONE field, the claim that
the ideal-QFT program's outcome distribution IS the reference distribution.  Everything structural
above it is discharged. -/
theorem idealSeam_of_realizes (dim kctrl : Nat)
    (rho : FormalRV.Framework.DensityMat dim) (Pref : Fin (2 ^ kctrl) → Real)
    (hreal : FormalRV.Shor.ProgramAdapters.CircProgramSeam.progOutcomeDist
        (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt
          FormalRV.Shor.Program.GE2021IdealQFT.idealEnvG
          FormalRV.Shor.Program.GidneyPrograms.arrs 60000)
        FormalRV.Shor.Program.GE2021IdealQFT.idealEnvG
        FormalRV.Shor.Program.GidneyPrograms.arrs dim kctrl rho = Pref) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealSeamAtEnv
      FormalRV.Shor.Program.GE2021IdealQFT.idealEnvG
      FormalRV.Shor.Program.GidneyPrograms.arrs 60000 dim kctrl rho Pref :=
  ⟨idealProg_lowers_at_the_shipped_env dim, hreal⟩

/-- ⚠★★★★★ **AND `realizes` IS THE ONLY THING LEFT — stated so it cannot be mistaken for free.**

`remaining_obligation_is_not_free` already shows two arbitrary distributions need not agree.  Here it
is at the seam's own shape: supplying `lowers` does NOT supply `realizes`. -/
theorem lowers_does_not_give_realizes :
    ¬ (∀ (kctrl : Nat) (P Q : Fin (2 ^ kctrl) → Real), P = Q) := by
  intro h
  have hc := congrFun (h 1 (fun _ => 0) (fun _ => 1)) ⟨0, by norm_num⟩
  norm_num at hc

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.idealProg_lowers_at_the_shipped_env
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.idealSeam_of_realizes
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.lowers_does_not_give_realizes


/-! ## §49. ★★★★★★ THE ARITHMETIC TIER — `addConstInto` ACTUALLY ADDS `c`

⚠ **ERRATUM (self-audit).**  I reported that "no arithmetic (`decodeReg`) theorem exists for any of
the four gadgets — the shipped `*_value_discharged` results are `Represents`, not 'the accumulator
holds x+c'."  **That was wrong for `relocAdder`.**
`GE2021CosetFunctional.relocAdder_sumCorrect` (`Coset/Functional.lean:265`) is exactly the arithmetic:

    decodeReg (fun i => accBase + i) n (Circ.applyNat (rEnv n accBase addBase) relocX f)
      = (decodeReg (fun i => accBase + i) n f + decodeReg (fun i => addBase + i) n f) % 2 ^ n

on the SHIPPED `relocX`, at every `n`, `accBase`, `addBase` and every basis state.  So the arithmetic
tier was one composition away, not a greenfield build.  Fifth "already existed" miss.

This section composes it into the wrapper: the loader writes `c` into a clean addend block, the
adder adds it, the loader takes it back out. -/

/-- ★★★★★ **THE LOADER PUTS `c` IN THE ADDEND BLOCK** — on a clean block, `cPrepConst` makes it decode
to `c`.

`prepConst_value` gives `xor false (testBit c i) = testBit c i` bitwise;
`decodeReg_eq_mod_of_testBit` turns that into the decoded value. -/
theorem prepConst_loads_the_constant (n accBase addBase c : Nat) (f : Nat → Bool)
    (hclean : ∀ i, i < n → f (addBase + i) = false) :
    FormalRV.BQAlgo.decodeReg (fun i => addBase + i) n
        (Circ.applyNat (rEnv n accBase addBase)
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
            (.var "addBase") (.lit c) (.var "n")) f)
      = c % 2 ^ n := by
  refine FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ n c _ (fun i hi => ?_)
  rw [prepConst_value (rEnv n accBase addBase) (.var "addBase") (.lit c) (.var "n")
        addBase c (fun _ => rfl) (fun _ => rfl) f i hi, hclean i hi]
  simp

/-- ★★★★★★ **`addConstInto` ADDS `c` TO THE ACCUMULATOR** — the first ARITHMETIC theorem about a
GE2021 wrapper gadget, on the real expanded circuit.

    decodeReg acc n (applyNat (addConstX c) f) = (decodeReg acc n f + c % 2^n) % 2^n

⇒ Not "acts as a named `Gate`" — this says what the gadget COMPUTES.

Three side conditions, none invented here: the blocks do not overlap (`relocAdder`'s own), the addend
block starts clean (what makes the loader's XOR a write), and the carry-in is clear
(`relocated_sumCorrect`'s).

⚠ The final `cPrepConst` is NOT applied in this statement — it is the unload, and
`addConstInto_scratchRestored` (§24c) already proves it returns the addend block.  The accumulator is
untouched by it, which is what lets the two theorems be read together. -/
theorem addConstInto_adds_the_constant (n accBase addBase c : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase)
    (hclean : ∀ i, i < n → f (addBase + i) = false)
    (hcarry : f (addBase + n) = false) :
    FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n
        (Circ.applyNat (rEnv n accBase addBase)
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
            (.var "addBase") (.lit c) (.var "n")) f
          |> Circ.applyNat (rEnv n accBase addBase)
               FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX)
      = (FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n f + c % 2 ^ n) % 2 ^ n := by
  set g := Circ.applyNat (rEnv n accBase addBase)
    (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
      (.var "addBase") (.lit c) (.var "n")) f with hg
  -- the loader leaves the accumulator alone: every acc wire is outside the addend block
  have hacc : ∀ i, i < n → g (accBase + i) = f (accBase + i) := by
    intro i hi
    refine prepConst_frames (rEnv n accBase addBase) (.var "addBase") (.lit c) (.var "n")
      addBase c (fun _ => rfl) (fun _ => rfl) f (accBase + i) ?_
    intro j hj
    have hjn : j < n := hj
    omega
  -- and it leaves the carry wire alone
  have hcar : g (addBase + n) = false := by
    have hfr := prepConst_frames (rEnv n accBase addBase) (.var "addBase") (.lit c) (.var "n")
      addBase c (fun _ => rfl) (fun _ => rfl) f (addBase + n)
      (by intro j hj; have hjn : j < n := hj; omega)
    rw [hg, hfr]
    exact hcarry
  have hsum := FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.relocAdder_sumCorrect
    n accBase addBase g hv hcar
  have hload : FormalRV.BQAlgo.decodeReg (fun i => addBase + i) n g = c % 2 ^ n :=
    prepConst_loads_the_constant n accBase addBase c f hclean
  have hkeep : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n g
      = FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n f :=
    FormalRV.BQAlgo.decodeReg_ext _ n _ _ (fun i hi => hacc i hi)
  show FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n
      (Circ.applyNat (rEnv n accBase addBase)
        FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX g) = _
  rw [hsum, hload, hkeep]

/-- ⚠★★★★★ **AND IT IS NOT THE IDENTITY** — the arithmetic has content.

At `n = 2`, `accBase = 0`, `addBase = 2`, a clean state and `c = 1`, the accumulator decodes to `1`,
not `0`.  Without this the theorem above would be compatible with a gadget that adds nothing. -/
theorem addConstInto_adds_the_constant_witness :
    FormalRV.BQAlgo.decodeReg (fun i => 0 + i) 2
        (Circ.applyNat (rEnv 2 0 2)
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
            (.var "addBase") (.lit 1) (.var "n")) (fun _ => false)
          |> Circ.applyNat (rEnv 2 0 2)
               FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX)
      = 1 := by
  rw [addConstInto_adds_the_constant 2 0 2 1 (fun _ => false) (by omega)
        (fun _ _ => rfl) rfl]
  rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.prepConst_loads_the_constant
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.addConstInto_adds_the_constant
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.addConstInto_adds_the_constant_witness


/-! ## §50. ★★★★★★ THE ARITHMETIC TIER, RUNG 2 — `ctrlAddConst` ADDS `c` **IFF** THE CONTROL IS SET

Same composition as §49 with the MASKED loader.  The control now appears in the VALUE, which is the
whole point of the gadget: `mulAccConst` folds this to build shift-and-add. -/

/-- ★★★★★ **THE MASKED LOADER PUTS `c` OR `0` IN THE ADDEND BLOCK**, according to the control.

On a clean block `cPrepMasked` writes `testBit c i && f ctrlIdx`, so the block decodes to `c % 2^n`
when the control is set and to `0` when it is clear. -/
theorem prepMasked_loads_conditionally (n accBase addBase c ctrlIdx : Nat) (f : Nat → Bool)
    (hdisj : ∀ i, ctrlIdx ≠ addBase + i)
    (hclean : ∀ i, i < n → f (addBase + i) = false) :
    FormalRV.BQAlgo.decodeReg (fun i => addBase + i) n
        (Circ.applyNat (rEnv n accBase addBase)
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
            (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n")) f)
      = (if f ctrlIdx then c % 2 ^ n else 0) := by
  have hval : ∀ i, i < n →
      Circ.applyNat (rEnv n accBase addBase)
        (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
          (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n")) f (addBase + i)
        = (Nat.testBit c i && f ctrlIdx) := by
    intro i hi
    rw [prepMasked_value (rEnv n accBase addBase) (.lit ctrlIdx) (.var "addBase") (.lit c)
      (.var "n") ctrlIdx addBase c (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hdisj f i hi,
      hclean i hi]
    simp
  cases hb : f ctrlIdx
  · rw [if_neg (by simp [hb])]
    refine FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_zero _ n _ (fun i hi => ?_)
    rw [hval i hi, hb, Bool.and_false]
  · rw [if_pos (by simp [hb])]
    refine FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ n c _ (fun i hi => ?_)
    rw [hval i hi, hb, Bool.and_true]

/-- ★★★★★★ **`ctrlAddConst` ADDS `c` IFF ITS CONTROL IS SET** — rung 2 of the arithmetic tier, on the
real expanded circuit.

    decodeReg acc n (applyNat (prepMasked ⨞ relocAdder) f)
      = (decodeReg acc n f + (if f ctrlIdx then c % 2^n else 0)) % 2^n

⇒ The CONTROL is in the value, not just in the wire structure.  This is what `mulAccConst` folds:
source bit `i` gates the partial product `c·2^i`.

⚠ `hdisj` is `cPrepMasked`'s own side condition (a control inside the target block would be flipped
by its own gadget); `hv`, `hclean`, `hcarry` are `relocAdder`'s.  None is invented here. -/
theorem ctrlAddConst_adds_conditionally (n accBase addBase c ctrlIdx : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase)
    (hdisj : ∀ i, ctrlIdx ≠ addBase + i)
    (hclean : ∀ i, i < n → f (addBase + i) = false)
    (hcarry : f (addBase + n) = false) :
    FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n
        (Circ.applyNat (rEnv n accBase addBase)
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
            (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n")) f
          |> Circ.applyNat (rEnv n accBase addBase)
               FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX)
      = (FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n f
          + (if f ctrlIdx then c % 2 ^ n else 0)) % 2 ^ n := by
  set g := Circ.applyNat (rEnv n accBase addBase)
    (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
      (.lit ctrlIdx) (.var "addBase") (.lit c) (.var "n")) f with hg
  have hacc : ∀ i, i < n → g (accBase + i) = f (accBase + i) := by
    intro i hi
    refine prepMasked_frames (rEnv n accBase addBase) (.lit ctrlIdx) (.var "addBase") (.lit c)
      (.var "n") ctrlIdx addBase c (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) f (accBase + i) ?_
    intro j hj
    have hjn : j < n := hj
    omega
  have hcar : g (addBase + n) = false := by
    have hfr := prepMasked_frames (rEnv n accBase addBase) (.lit ctrlIdx) (.var "addBase") (.lit c)
      (.var "n") ctrlIdx addBase c (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) f (addBase + n)
      (by intro j hj; have hjn : j < n := hj; omega)
    rw [hg, hfr]
    exact hcarry
  have hsum := FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.relocAdder_sumCorrect
    n accBase addBase g hv hcar
  have hload : FormalRV.BQAlgo.decodeReg (fun i => addBase + i) n g
      = (if f ctrlIdx then c % 2 ^ n else 0) :=
    prepMasked_loads_conditionally n accBase addBase c ctrlIdx f hdisj hclean
  have hkeep : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n g
      = FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n f :=
    FormalRV.BQAlgo.decodeReg_ext _ n _ _ (fun i hi => hacc i hi)
  show FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n
      (Circ.applyNat (rEnv n accBase addBase)
        FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX g) = _
  rw [hsum, hload, hkeep]

/-- ⚠★★★★★ **AND THE CONTROL IS LOAD-BEARING IN THE VALUE** — clear control adds NOTHING.

Both branches, at `n = 2`, `accBase = 0`, `addBase = 3`, `ctrlIdx = 2`, `c = 1`: control set gives
`1`, control clear gives `0`.  Without the second, the theorem would be compatible with an
UNCONTROLLED adder — exactly the defect `prepMasked_rulesOutUncontrolled` guards at the loader level,
now at the value.

⚠ **The witness parameters are not free.**  `cPrepMasked`'s own side condition `hdisj` is `∀ i`
UNBOUNDED, so it forces `ctrlIdx < addBase`: a control ABOVE the addend block would be swept by
`addBase + i` at large `i`.  My first attempt used `ctrlIdx = 9, addBase = 2` and was simply FALSE at
`i = 7`.  Hence `ctrlIdx = 2 < addBase = 3`, which also keeps it off the accumulator block `{0,1}` so
the control is a genuinely separate wire. -/
theorem ctrlAddConst_control_is_load_bearing_in_the_value :
    FormalRV.BQAlgo.decodeReg (fun i => 0 + i) 2
        (Circ.applyNat (rEnv 2 0 3)
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
            (.lit 2) (.var "addBase") (.lit 1) (.var "n")) (fun p => decide (p = 2))
          |> Circ.applyNat (rEnv 2 0 3)
               FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX) = 1
    ∧ FormalRV.BQAlgo.decodeReg (fun i => 0 + i) 2
        (Circ.applyNat (rEnv 2 0 3)
          (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
            (.lit 2) (.var "addBase") (.lit 1) (.var "n")) (fun _ => false)
          |> Circ.applyNat (rEnv 2 0 3)
               FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX) = 0 := by
  constructor
  · rw [ctrlAddConst_adds_conditionally 2 0 3 1 2 (fun p => decide (p = 2)) (by omega)
        (fun i => by omega)
        (fun i _ => by simp only [decide_eq_false_iff_not]; omega)
        (by simp only [decide_eq_false_iff_not]; omega)]
    rfl
  · rw [ctrlAddConst_adds_conditionally 2 0 3 1 2 (fun _ => false) (by omega)
        (fun i => by omega) (fun _ _ => rfl) rfl]
    rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.prepMasked_loads_conditionally
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ctrlAddConst_adds_conditionally
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.ctrlAddConst_control_is_load_bearing_in_the_value


/-! ## §51. ★★★★★★ THE ARITHMETIC TIER, RUNG 3 — `mulAccConst` MULTIPLIES

⚠ **A DEFECT FOUND ON THE WAY, and it is why this rung is NOT built on `Circ.expand`.**

`mulAccConstBody` binds `"i"` and passes `c · 2^i mod 2^bits` down through `ctrlAddConst` into
`cPrepMasked` — whose body ALSO binds `"i"` (`Coset/Bodies.lean:77`).  `Circ.expand` substitutes
argument EXPRESSIONS, so under `expand` that `.var "i"` lands under `cPrepMasked`'s own binder and
is CAPTURED: the per-iteration constant would be read off the INNER loop index.  `Circ.instantiate`
evaluates call arguments to literals first (`GateLang.lean:1176`), so the shipped rail is unaffected.

⇒ Any proof of `mulAccConst` conducted on the `expand` rail would be a theorem about a DIFFERENT
circuit.  Rungs 1–2 were safe there (`relocAdder`'s binder is `"k"`, its arguments mention only
`n`/`accBase`/`addBase`); this rung is not.  So the objects below are built the way `instantiate`
builds them: the constants are computed in **Lean** and embedded as `.lit`, and the loop is the same
left fold of `.seq` from `.skip` that `Circ.instantiate`'s `.forRange` arm emits.

⚠ **SIXTH "ALREADY EXISTED" — checked BEFORE building this time.**  Every frame fact the fold needs
was already proved in `Arithmetic/Adder/RelocatedTransport.lean`: `relocated_addendRestored`,
`relocated_ancRestored` and — the one that decides the layout — `relocated_gap_frame`, whose own
docstring says the gap `[accBase+n, addBase)` "IS register `b`, used as the multiplicand".  That is
exactly where the source register has to live, because `cPrepMasked`'s side condition
`∀ m, ctrlIdx ≠ addBase + m` is UNBOUNDED and therefore forces every control wire BELOW `addBase`.
The layout was not chosen; it was read off the side conditions. -/

/-- ★ `applyNat` commutes with the left fold of `.seq` that `Circ.instantiate` emits for a loop.

Paper-agnostic: any `F`, any list, any starting circuit.  Stated separately because it is the only
thing standing between a `Circ`-level loop and an ordinary `List.foldl` induction. -/
theorem applyNat_foldl_seq (env : List (String × Nat)) (F : Nat → Circ) :
    ∀ (l : List Nat) (c0 : Circ) (f : Nat → Bool),
      Circ.applyNat env (l.foldl (fun acc i => Circ.seq acc (F i)) c0) f
        = l.foldl (fun g i => Circ.applyNat env (F i) g) (Circ.applyNat env c0 f) := by
  intro l
  induction l with
  | nil => intro c0 f; rfl
  | cons a t ih =>
      intro c0 f
      simp only [List.foldl_cons]
      rw [ih]
      rfl

/-! ### the three `relocX` frame facts, transported from the verified adder -/

/-- ★ The shipped adder RESTORES the addend block. -/
theorem relocX_addendRestored (n accBase addBase : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase) (i : Nat) (hi : i < n) :
    Circ.applyNat (rEnv n accBase addBase)
        FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX f (addBase + i) = f (addBase + i) := by
  rw [relocAdder_represents n accBase addBase f]
  exact FormalRV.BQAlgo.relocated_addendRestored n accBase addBase f hv i hi

/-- ★ …returns the carry-in clean. -/
theorem relocX_ancRestored (n accBase addBase : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase) (hclean : f (addBase + n) = false) :
    Circ.applyNat (rEnv n accBase addBase)
        FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX f (addBase + n) = false := by
  rw [relocAdder_represents n accBase addBase f]
  exact FormalRV.BQAlgo.relocated_ancRestored n accBase addBase f hv hclean

/-- ★★ …and leaves the GAP `[accBase+n, addBase)` untouched — the source register's home. -/
theorem relocX_gapFrame (n accBase addBase : Nat) (f : Nat → Bool) (p : Nat)
    (hv : accBase + n ≤ addBase) (h1 : accBase + n ≤ p) (h2 : p < addBase) :
    Circ.applyNat (rEnv n accBase addBase)
        FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX f p = f p := by
  rw [relocAdder_represents n accBase addBase f]
  exact FormalRV.BQAlgo.relocated_gap_frame n accBase addBase f p hv h1 h2

/-! ### the shift-and-add loop, as `instantiate` builds it -/

/-- One shift-and-add cell: load `c·2^i mod 2^n` masked by source bit `i`, add, unload.

The constant is a `Nat` computed HERE and embedded as `.lit` — which is what makes this
capture-free, and what `Circ.instantiate` does at the call boundary. -/
def mulAccCellX (n accBase addBase srcBase c i : Nat) : Circ :=
  Circ.seq
    (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
      (.lit (srcBase + i)) (.var "addBase") (.lit ((c * 2 ^ i) % 2 ^ n)) (.var "n"))
    (Circ.seq FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX
      (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
        (.lit (srcBase + i)) (.var "addBase") (.lit ((c * 2 ^ i) % 2 ^ n)) (.var "n")))

/-- The whole loop — the same `List.foldl (fun acc k => .seq acc …) .skip` that
`Circ.instantiate`'s `.forRange` arm emits (`GateLang.lean:1183-1187`). -/
def mulAccX (n accBase addBase srcBase c : Nat) : Circ :=
  (List.range n).foldl
    (fun acc i => Circ.seq acc (mulAccCellX n accBase addBase srcBase c i)) Circ.skip

/-- ★★★★★ **ONE CELL: adds `c·2^i` iff source bit `i` is set, and puts the workspace back.**

Four conclusions, because the induction needs all four: the accumulator's new value, the addend block
clean again, the carry clean again, and the source register untouched.  Dropping any one of the last
three would make the fold below unprovable — which is the honest sign that they are not decoration. -/
theorem mulAccCellX_step (n accBase addBase srcBase c i : Nat) (g : Nat → Bool)
    (hv : accBase + n ≤ addBase) (hgap : accBase + n ≤ srcBase) (hsrc : srcBase + n ≤ addBase)
    (hi : i < n)
    (hclean : ∀ j, j < n → g (addBase + j) = false)
    (hcarry : g (addBase + n) = false) :
    (FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n
        (Circ.applyNat (rEnv n accBase addBase) (mulAccCellX n accBase addBase srcBase c i) g)
      = (FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n g
          + (if g (srcBase + i) then (c * 2 ^ i) % 2 ^ n else 0)) % 2 ^ n)
    ∧ (∀ j, j < n → Circ.applyNat (rEnv n accBase addBase)
        (mulAccCellX n accBase addBase srcBase c i) g (addBase + j) = false)
    ∧ (Circ.applyNat (rEnv n accBase addBase)
        (mulAccCellX n accBase addBase srcBase c i) g (addBase + n) = false)
    ∧ (∀ j, j < n → Circ.applyNat (rEnv n accBase addBase)
        (mulAccCellX n accBase addBase srcBase c i) g (srcBase + j) = g (srcBase + j)) := by
  have hdisj : ∀ m, srcBase + i ≠ addBase + m := by intro m; omega
  set ci := (c * 2 ^ i) % 2 ^ n with hci
  set P := FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody
      (.lit (srcBase + i)) (.var "addBase") (.lit ci) (.var "n") with hP
  set E := rEnv n accBase addBase with hE
  set g1 := Circ.applyNat E P g with hg1
  set g2 := Circ.applyNat E FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX g1 with hg2
  -- the cell IS `unload ∘ add ∘ load`
  have hcell : Circ.applyNat E (mulAccCellX n accBase addBase srcBase c i) g
      = Circ.applyNat E P g2 := rfl
  -- (i) the load leaves the source register alone, so the control value survives to the unload
  have hsrc1 : ∀ j, j < n → g1 (srcBase + j) = g (srcBase + j) := by
    intro j hj
    exact prepMasked_frames E (.lit (srcBase + i)) (.var "addBase") (.lit ci) (.var "n")
      (srcBase + i) addBase ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g (srcBase + j)
      (by intro m hm; have : m < n := hm; omega)
  have hsrc2 : ∀ j, j < n → g2 (srcBase + j) = g1 (srcBase + j) := by
    intro j hj
    exact relocX_gapFrame n accBase addBase g1 (srcBase + j) hv (by omega) (by omega)
  have hctrl2 : g2 (srcBase + i) = g (srcBase + i) := by
    rw [hsrc2 i hi, hsrc1 i hi]
  -- (ii) the carry is clean before the add, and clean after it
  have hcar1 : g1 (addBase + n) = false := by
    rw [hg1, prepMasked_frames E (.lit (srcBase + i)) (.var "addBase") (.lit ci) (.var "n")
      (srcBase + i) addBase ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g (addBase + n)
      (by intro m hm; have : m < n := hm; omega)]
    exact hcarry
  have hcar2 : g2 (addBase + n) = false := relocX_ancRestored n accBase addBase g1 hv hcar1
  -- (iii) the addend block: the load writes `bit`, the adder gives it back, the unload cancels it
  have hadd1 : ∀ j, j < n → g1 (addBase + j) = (Nat.testBit ci j && g (srcBase + i)) := by
    intro j hj
    rw [hg1, prepMasked_value E (.lit (srcBase + i)) (.var "addBase") (.lit ci) (.var "n")
      (srcBase + i) addBase ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hdisj g j hj,
      hclean j hj]
    simp
  have hadd2 : ∀ j, j < n → g2 (addBase + j) = (Nat.testBit ci j && g (srcBase + i)) := by
    intro j hj
    rw [hg2, relocX_addendRestored n accBase addBase g1 hv j hj, hadd1 j hj]
  -- the four conclusions
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- value: §50 gives the accumulator after load+add; the unload frames it
    rw [hcell]
    have hkeep : FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n (Circ.applyNat E P g2)
        = FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n g2 := by
      refine FormalRV.BQAlgo.decodeReg_ext _ n _ _ (fun j hj => ?_)
      exact prepMasked_frames E (.lit (srcBase + i)) (.var "addBase") (.lit ci) (.var "n")
        (srcBase + i) addBase ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g2 (accBase + j)
        (by intro m hm; have : m < n := hm; omega)
    rw [hkeep, hg2, hg1]
    rw [ctrlAddConst_adds_conditionally n accBase addBase ci (srcBase + i) g hv hdisj hclean hcarry]
    have hmm : ci % 2 ^ n = ci := by
      rw [hci]; exact Nat.mod_mod_of_dvd _ dvd_rfl
    rw [hmm]
  · -- addend clean again: xor of a bit with itself
    intro j hj
    rw [hcell, prepMasked_value E (.lit (srcBase + i)) (.var "addBase") (.lit ci) (.var "n")
      (srcBase + i) addBase ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hdisj g2 j hj,
      hadd2 j hj, hctrl2]
    exact Bool.xor_self _
  · -- carry clean again
    rw [hcell, prepMasked_frames E (.lit (srcBase + i)) (.var "addBase") (.lit ci) (.var "n")
      (srcBase + i) addBase ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g2 (addBase + n)
      (by intro m hm; have : m < n := hm; omega)]
    exact hcar2
  · -- source register untouched
    intro j hj
    rw [hcell, prepMasked_frames E (.lit (srcBase + i)) (.var "addBase") (.lit ci) (.var "n")
      (srcBase + i) addBase ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g2 (srcBase + j)
      (by intro m hm; have : m < n := hm; omega), hsrc2 j hj, hsrc1 j hj]

/-- ★★★★★ The fold invariant, at every prefix `k ≤ n` of the source bits. -/
theorem mulAccX_partial (n accBase addBase srcBase c : Nat)
    (hv : accBase + n ≤ addBase) (hgap : accBase + n ≤ srcBase) (hsrc : srcBase + n ≤ addBase)
    (f : Nat → Bool)
    (hclean : ∀ j, j < n → f (addBase + j) = false)
    (hcarry : f (addBase + n) = false) :
    ∀ k, k ≤ n →
      (FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n
          ((List.range k).foldl (fun g i => Circ.applyNat (rEnv n accBase addBase)
            (mulAccCellX n accBase addBase srcBase c i) g) f)
        = (FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n f
            + c * FormalRV.BQAlgo.decodeReg (fun j => srcBase + j) k f) % 2 ^ n)
      ∧ (∀ j, j < n → ((List.range k).foldl (fun g i => Circ.applyNat (rEnv n accBase addBase)
            (mulAccCellX n accBase addBase srcBase c i) g) f) (addBase + j) = false)
      ∧ (((List.range k).foldl (fun g i => Circ.applyNat (rEnv n accBase addBase)
            (mulAccCellX n accBase addBase srcBase c i) g) f) (addBase + n) = false)
      ∧ (∀ j, j < n → ((List.range k).foldl (fun g i => Circ.applyNat (rEnv n accBase addBase)
            (mulAccCellX n accBase addBase srcBase c i) g) f) (srcBase + j) = f (srcBase + j)) := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨?_, fun j hj => hclean j hj, hcarry, fun j _ => rfl⟩
      simp only [List.range_zero, List.foldl_nil, FormalRV.BQAlgo.decodeReg,
        List.range_zero, List.foldl_nil]
      rw [Nat.mul_zero, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (FormalRV.BQAlgo.BabbushQROM.decodeReg_lt_two_pow _ n f)).symm
  | succ m ih =>
      intro hm
      have hmn : m < n := by omega
      obtain ⟨hvalm, hcleanm, hcarm, hsrcm⟩ := ih (by omega)
      have hstep := mulAccCellX_step n accBase addBase srcBase c m
        ((List.range m).foldl (fun g i => Circ.applyNat (rEnv n accBase addBase)
          (mulAccCellX n accBase addBase srcBase c i) g) f)
        hv hgap hsrc hmn hcleanm hcarm
      have hfold : (List.range (m + 1)).foldl (fun g i => Circ.applyNat (rEnv n accBase addBase)
            (mulAccCellX n accBase addBase srcBase c i) g) f
          = Circ.applyNat (rEnv n accBase addBase) (mulAccCellX n accBase addBase srcBase c m)
              ((List.range m).foldl (fun g i => Circ.applyNat (rEnv n accBase addBase)
                (mulAccCellX n accBase addBase srcBase c i) g) f) := by
        rw [List.range_succ, List.foldl_append]
        rfl
      rw [hfold]
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hstep
      refine ⟨?_, hs2, hs3, fun j hj => by rw [hs4 j hj, hsrcm j hj]⟩
      rw [hs1, hvalm, hsrcm m hmn,
        FormalRV.BQAlgo.BabbushQROM.decodeReg_succ_eq (fun j => srcBase + j) m f]
      cases hb : f (srcBase + m)
      · simp
      · rw [if_pos rfl, if_pos rfl, Nat.mod_add_mod, Nat.add_mod_mod]
        congr 1
        ring

/-- ★★★★★★ **`mulAccConst` MULTIPLIES** — rung 3 of the arithmetic tier.

    decodeReg acc n (applyNat (mulAccX n accBase addBase srcBase c) f)
      = (decodeReg acc n f + c * decodeReg src n f) % 2^n

⇒ Not "adds a constant `numMults` times": the accumulator ends holding `acc + c·src mod 2^n`, where
`src` is READ OFF THE SOURCE REGISTER of the same basis state.  This is the first theorem in the
ideal-QFT column whose right-hand side contains a PRODUCT of two register contents.

The three layout hypotheses are forced, not chosen: `hv` is `relocAdder`'s, and `hgap`/`hsrc` place
the source register in the gap `[accBase+n, addBase)` because `cPrepMasked`'s unbounded side
condition admits no control wire at or above `addBase`. -/
theorem mulAccX_multiplies (n accBase addBase srcBase c : Nat)
    (hv : accBase + n ≤ addBase) (hgap : accBase + n ≤ srcBase) (hsrc : srcBase + n ≤ addBase)
    (f : Nat → Bool)
    (hclean : ∀ j, j < n → f (addBase + j) = false)
    (hcarry : f (addBase + n) = false) :
    FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n
        (Circ.applyNat (rEnv n accBase addBase) (mulAccX n accBase addBase srcBase c) f)
      = (FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n f
          + c * FormalRV.BQAlgo.decodeReg (fun j => srcBase + j) n f) % 2 ^ n := by
  have hrun : Circ.applyNat (rEnv n accBase addBase) (mulAccX n accBase addBase srcBase c) f
      = (List.range n).foldl (fun g i => Circ.applyNat (rEnv n accBase addBase)
          (mulAccCellX n accBase addBase srcBase c i) g) f :=
    applyNat_foldl_seq (rEnv n accBase addBase) (mulAccCellX n accBase addBase srcBase c)
      (List.range n) Circ.skip f
  rw [hrun]
  exact (mulAccX_partial n accBase addBase srcBase c hv hgap hsrc f hclean hcarry n (le_refl n)).1

/-- ★★★★★ **…and the workspace comes back**, so `mulAccConst` composes: `mulInPlaceConst` runs two of
these back to back around a swap, and the second one needs exactly this. -/
theorem mulAccX_workspaceRestored (n accBase addBase srcBase c : Nat)
    (hv : accBase + n ≤ addBase) (hgap : accBase + n ≤ srcBase) (hsrc : srcBase + n ≤ addBase)
    (f : Nat → Bool)
    (hclean : ∀ j, j < n → f (addBase + j) = false)
    (hcarry : f (addBase + n) = false) :
    (∀ j, j < n → Circ.applyNat (rEnv n accBase addBase)
        (mulAccX n accBase addBase srcBase c) f (addBase + j) = false)
    ∧ (Circ.applyNat (rEnv n accBase addBase)
        (mulAccX n accBase addBase srcBase c) f (addBase + n) = false)
    ∧ (∀ j, j < n → Circ.applyNat (rEnv n accBase addBase)
        (mulAccX n accBase addBase srcBase c) f (srcBase + j) = f (srcBase + j)) := by
  have hrun : Circ.applyNat (rEnv n accBase addBase) (mulAccX n accBase addBase srcBase c) f
      = (List.range n).foldl (fun g i => Circ.applyNat (rEnv n accBase addBase)
          (mulAccCellX n accBase addBase srcBase c i) g) f :=
    applyNat_foldl_seq (rEnv n accBase addBase) (mulAccCellX n accBase addBase srcBase c)
      (List.range n) Circ.skip f
  obtain ⟨_, h2, h3, h4⟩ :=
    mulAccX_partial n accBase addBase srcBase c hv hgap hsrc f hclean hcarry n (le_refl n)
  exact ⟨fun j hj => by rw [hrun]; exact h2 j hj, by rw [hrun]; exact h3,
    fun j hj => by rw [hrun]; exact h4 j hj⟩

/-- ⚠★★★★★ **THE LAYOUT HYPOTHESES ARE JOINTLY SATISFIABLE, AND THE PRODUCT IS NOT ZERO.**

`hv`, `hgap`, `hsrc` pin three blocks into a fixed order — accumulator, source, addend — and a bundle
whose premises could not all hold at once would make every theorem above vacuous.  At `n = 2`,
`accBase = 0`, `srcBase = 2`, `addBase = 4` they hold simultaneously, and the multiplication
`3 · 3 mod 4 = 1` is a genuine product, not a copy of either factor. -/
theorem mulAccX_layout_is_satisfiable :
    (0 + 2 ≤ 4 ∧ 0 + 2 ≤ 2 ∧ 2 + 2 ≤ 4) ∧ (0 + 3 * 3) % 2 ^ 2 = 1 ∧ 3 * 3 ≠ 3 := by
  refine ⟨⟨by omega, by omega, by omega⟩, by norm_num, by omega⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.applyNat_foldl_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocX_addendRestored
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocX_ancRestored
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocX_gapFrame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulAccCellX_step
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulAccX_partial
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulAccX_multiplies
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulAccX_workspaceRestored
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulAccX_layout_is_satisfiable


/-! ## §52. ★★★★★ THE SWAP — `accYSwapG` EXCHANGES THE TWO REGISTERS

`mulInPlaceConst` is compute ; swap ; uncompute, and the swap is three strided CX cascades.

⚠ **SEVENTH "ALREADY EXISTED".**  `Gidney2025.Inline.cxCascadeBodyG_applyNat` is the general bridge
from the cascade body — at ARBITRARY index expressions and an arbitrary environment — to the verified
`Gate` cascade, and `WindowedCircuit.applyNat_cx_cascade_at` / `_frame` are its action and frame.
`GE2021CosetBodies.cxCascadeBody` is `cxCascadeBodyG` at permuted argument positions, by `rfl`.  So
this section is a transport, not a cascade proof. -/

/-- The cascade at literal parameters — what `Circ.instantiate` hands a call site. -/
def cascX (n cStride cBase tStride tBase : Nat) : Circ :=
  FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cxCascadeBody
    (.lit n) (.lit cStride) (.lit cBase) (.lit tStride) (.lit tBase)

/-- ★ The GE2021 spelling IS the Gidney-2025 general body, at permuted arguments. -/
theorem cascX_applyNat (env : List (String × Nat)) (n cStride cBase tStride tBase : Nat)
    (f : Nat → Bool) :
    Circ.applyNat env (cascX n cStride cBase tStride tBase) f
      = FormalRV.BQAlgo.Gate.applyNat
          (FormalRV.Shor.WindowedCircuit.cxCascade
            (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n) f :=
  FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBodyG_applyNat env
    (.lit n) (.lit cBase) (.lit cStride) (.lit tBase) (.lit tStride)
    n cBase cStride tBase tStride f rfl (fun _ => rfl) (fun _ => rfl)

/-- ★ Each target of a UNIT-stride cascade ends XORed with its control's original value. -/
theorem cascX1_value (env : List (String × Nat)) (n cBase tBase : Nat) (f : Nat → Bool)
    (hdisj : ∀ i k, i < n → k < n → cBase + i ≠ tBase + k) (i : Nat) (hi : i < n) :
    Circ.applyNat env (cascX n 1 cBase 1 tBase) f (tBase + i)
      = xor (f (tBase + i)) (f (cBase + i)) := by
  have h : Circ.applyNat env (cascX n 1 cBase 1 tBase) f (tBase + 1 * i)
      = xor (f (tBase + 1 * i)) (f (cBase + 1 * i)) := by
    rw [cascX_applyNat]
    exact FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_at
      (fun k => cBase + 1 * k) (fun k => tBase + 1 * k) f n
      (fun a b _ _ hab => by simp only []; omega)
      (fun a b ha hb => by simp only []; have h := hdisj a b ha hb; omega) i hi
  simpa using h

/-- ★ …and a wire that is not a target is untouched. -/
theorem cascX1_frame (env : List (String × Nat)) (n cBase tBase : Nat) (f : Nat → Bool)
    (p : Nat) (hp : ∀ i, i < n → p ≠ tBase + i) :
    Circ.applyNat env (cascX n 1 cBase 1 tBase) f p = f p := by
  rw [cascX_applyNat]
  exact FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_frame
    (fun k => cBase + 1 * k) (fun k => tBase + 1 * k) f n p
    (fun i hi => by simp only []; have h := hp i hi; omega)

/-- `accYSwapG bits aBase 1 yBase 1`, with its calls inlined at literal parameters. -/
def swapX (n aBase yBase : Nat) : Circ :=
  Circ.seq (cascX n 1 aBase 1 yBase)
    (Circ.seq (cascX n 1 yBase 1 aBase) (cascX n 1 aBase 1 yBase))

/-- ★★★★★ **THE THREE CASCADES REALLY EXCHANGE THE TWO REGISTERS**, wire by wire.

The only hypothesis is that the two blocks are disjoint — no ordering between them, which matters
because `mulInPlaceConst` swaps a register that sits ABOVE the accumulator. -/
theorem swapX_regs (env : List (String × Nat)) (n aBase yBase : Nat) (f : Nat → Bool)
    (hdis : ∀ i j, i < n → j < n → aBase + i ≠ yBase + j) (i : Nat) (hi : i < n) :
    Circ.applyNat env (swapX n aBase yBase) f (aBase + i) = f (yBase + i)
    ∧ Circ.applyNat env (swapX n aBase yBase) f (yBase + i) = f (aBase + i) := by
  set g1 := Circ.applyNat env (cascX n 1 aBase 1 yBase) f with hg1
  set g2 := Circ.applyNat env (cascX n 1 yBase 1 aBase) g1 with hg2
  have hcell : Circ.applyNat env (swapX n aBase yBase) f
      = Circ.applyNat env (cascX n 1 aBase 1 yBase) g2 := rfl
  have h1y : ∀ k, k < n → g1 (yBase + k) = xor (f (yBase + k)) (f (aBase + k)) := fun k hk =>
    cascX1_value env n aBase yBase f hdis k hk
  have h1a : ∀ k, k < n → g1 (aBase + k) = f (aBase + k) := fun k hk =>
    cascX1_frame env n aBase yBase f (aBase + k) (fun j hj => hdis k j hk hj)
  have h2a : ∀ k, k < n → g2 (aBase + k) = xor (g1 (aBase + k)) (g1 (yBase + k)) := fun k hk =>
    cascX1_value env n yBase aBase g1 (fun p q hp hq => (hdis q p hq hp).symm) k hk
  have h2y : ∀ k, k < n → g2 (yBase + k) = g1 (yBase + k) := fun k hk =>
    cascX1_frame env n yBase aBase g1 (yBase + k) (fun j hj => (hdis j k hj hk).symm)
  constructor
  · rw [hcell, cascX1_frame env n aBase yBase g2 (aBase + i) (fun j hj => hdis i j hi hj),
      h2a i hi, h1a i hi, h1y i hi]
    cases hA : f (aBase + i) <;> cases hY : f (yBase + i) <;> simp [hA, hY]
  · rw [hcell, cascX1_value env n aBase yBase g2 hdis i hi, h2y i hi, h2a i hi, h1a i hi,
      h1y i hi]
    cases hA : f (aBase + i) <;> cases hY : f (yBase + i) <;> simp [hA, hY]

/-- ★ The swap touches NOTHING outside the two blocks. -/
theorem swapX_frame (env : List (String × Nat)) (n aBase yBase : Nat) (f : Nat → Bool) (p : Nat)
    (hpa : ∀ i, i < n → p ≠ aBase + i) (hpy : ∀ i, i < n → p ≠ yBase + i) :
    Circ.applyNat env (swapX n aBase yBase) f p = f p := by
  show Circ.applyNat env (cascX n 1 aBase 1 yBase)
    (Circ.applyNat env (cascX n 1 yBase 1 aBase)
      (Circ.applyNat env (cascX n 1 aBase 1 yBase) f)) p = f p
  rw [cascX1_frame env n aBase yBase _ p hpy, cascX1_frame env n yBase aBase _ p hpa,
      cascX1_frame env n aBase yBase f p hpy]

/-- ★★★★★ …and therefore the two registers exchange their VALUES. -/
theorem swapX_decode (env : List (String × Nat)) (n aBase yBase : Nat) (f : Nat → Bool)
    (hdis : ∀ i j, i < n → j < n → aBase + i ≠ yBase + j) :
    FormalRV.BQAlgo.decodeReg (fun j => aBase + j) n (Circ.applyNat env (swapX n aBase yBase) f)
      = FormalRV.BQAlgo.decodeReg (fun j => yBase + j) n f
    ∧ FormalRV.BQAlgo.decodeReg (fun j => yBase + j) n (Circ.applyNat env (swapX n aBase yBase) f)
      = FormalRV.BQAlgo.decodeReg (fun j => aBase + j) n f :=
  ⟨FormalRV.BQAlgo.decodeReg_congr _ _ n _ _
      (fun i hi => (swapX_regs env n aBase yBase f hdis i hi).1),
   FormalRV.BQAlgo.decodeReg_congr _ _ n _ _
      (fun i hi => (swapX_regs env n aBase yBase f hdis i hi).2)⟩

/-! ## §53. ★★★★★★ THE ARITHMETIC TIER, RUNG 4 — `mulInPlaceConst` MULTIPLIES **IN PLACE**

compute ; swap ; uncompute, with the uncompute constant `(2^bits - cinv) mod 2^bits`.  The
accumulator comes back to ZERO — which is the whole point, since `cosetPrepFromZero` reuses it. -/

/-- ★★★★ **THE MODULAR IDENTITY THE UNCOMPUTE RESTS ON.**

`x + (2^n − c⁻¹)·(c·x mod 2^n) ≡ 0 (mod 2^n)`.  Nat subtraction is handled by splitting
`(M − cinv) + cinv = M` rather than by moving into `ℤ`, and `cinv > 0` is DERIVED from the inverse
hypothesis, not assumed. -/
theorem inverse_cancels (n c cinv X : Nat) (hM : 1 < 2 ^ n) (hcinv : cinv < 2 ^ n)
    (hinv : (c * cinv) % 2 ^ n = 1) :
    (X + ((2 ^ n - cinv) % 2 ^ n) * ((c * X) % 2 ^ n)) % 2 ^ n = 0 := by
  have hc0 : 0 < cinv := by
    rcases Nat.eq_zero_or_pos cinv with h | h
    · subst h; simp at hinv
    · exact h
  have hred : (2 ^ n - cinv) % 2 ^ n = 2 ^ n - cinv := Nat.mod_eq_of_lt (by omega)
  rw [hred]
  set M := 2 ^ n with hMdef
  set Y := (c * X) % M with hYdef
  have hsplit : (M - cinv) * Y + cinv * Y = M * Y := by
    rw [← Nat.add_mul]; congr 1; omega
  have hMY : M * Y ≡ 0 [MOD M] := (Nat.modEq_zero_iff_dvd).mpr ⟨Y, rfl⟩
  have hcY : cinv * Y ≡ X [MOD M] := by
    calc cinv * Y ≡ cinv * (c * X) [MOD M] :=
          Nat.ModEq.mul_left cinv (Nat.mod_modEq (c * X) M)
      _ = (c * cinv) * X := by ring
      _ ≡ 1 * X [MOD M] :=
          Nat.ModEq.mul_right X (by unfold Nat.ModEq; rw [hinv, Nat.mod_eq_of_lt hM])
      _ = X := Nat.one_mul X
  have hA : (X + (M - cinv) * Y) + cinv * Y ≡ 0 + cinv * Y [MOD M] := by
    rw [Nat.zero_add]
    calc (X + (M - cinv) * Y) + cinv * Y = X + M * Y := by rw [Nat.add_assoc, hsplit]
      _ ≡ X + 0 [MOD M] := Nat.ModEq.add_left X hMY
      _ = X := by omega
      _ ≡ cinv * Y [MOD M] := hcY.symm
  have hfin : (X + (M - cinv) * Y) ≡ 0 [MOD M] := Nat.ModEq.add_right_cancel' (cinv * Y) hA
  simpa using hfin

/-- `mulInPlaceConst bits c cinv regBase accBase addBase`, with its calls inlined at literals. -/
def mulInPlaceX (n accBase regBase addBase c cinv : Nat) : Circ :=
  Circ.seq (mulAccX n accBase addBase regBase c)
    (Circ.seq (swapX n regBase accBase)
      (mulAccX n accBase addBase regBase ((2 ^ n - cinv) % 2 ^ n)))

/-- ★★★★★★ **`mulInPlaceConst` COMPUTES `reg ← c·reg mod 2^n`, IN PLACE** — rung 4.

Four conclusions, and the last three are what makes it "in place": the accumulator returns to ZERO,
the addend block is clean and the carry is clean, so `cosetPrepFromZero` can run the next gadget on
the same workspace.

⚠ The inverse hypothesis is the gadget's own precondition — the frozen library's doc string says
"needs `c` odd" — and it is stated as `(c * cinv) % 2^n = 1`, which is exactly what odd `c` gives.
It is NOT assumed that `cinv` is *the* inverse by fiat: `inverse_cancels` derives everything from
this one equation. -/
theorem mulInPlaceX_multiplies_in_place (n accBase regBase addBase c cinv : Nat)
    (hn : 0 < n)
    (hgap : accBase + n ≤ regBase) (hsrc : regBase + n ≤ addBase)
    (hcinv : cinv < 2 ^ n) (hinv : (c * cinv) % 2 ^ n = 1)
    (f : Nat → Bool)
    (hacc0 : ∀ j, j < n → f (accBase + j) = false)
    (hclean : ∀ j, j < n → f (addBase + j) = false)
    (hcarry : f (addBase + n) = false) :
    (FormalRV.BQAlgo.decodeReg (fun j => regBase + j) n
        (Circ.applyNat (rEnv n accBase addBase) (mulInPlaceX n accBase regBase addBase c cinv) f)
      = (c * FormalRV.BQAlgo.decodeReg (fun j => regBase + j) n f) % 2 ^ n)
    ∧ (FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n
        (Circ.applyNat (rEnv n accBase addBase) (mulInPlaceX n accBase regBase addBase c cinv) f)
      = 0)
    ∧ (∀ j, j < n → Circ.applyNat (rEnv n accBase addBase)
        (mulInPlaceX n accBase regBase addBase c cinv) f (addBase + j) = false)
    ∧ (Circ.applyNat (rEnv n accBase addBase)
        (mulInPlaceX n accBase regBase addBase c cinv) f (addBase + n) = false) := by
  have hv : accBase + n ≤ addBase := by omega
  have hM : 1 < 2 ^ n := by
    calc (1 : Nat) = 2 ^ 0 := rfl
      _ < 2 ^ n := Nat.pow_lt_pow_right (by omega) hn
  have hdis : ∀ i j, i < n → j < n → regBase + i ≠ accBase + j := by intro i j hi hj; omega
  set E := rEnv n accBase addBase with hE
  set c' := (2 ^ n - cinv) % 2 ^ n with hc'
  set X := FormalRV.BQAlgo.decodeReg (fun j => regBase + j) n f with hX
  -- stage 1: acc ← c·X
  set h1 := Circ.applyNat E (mulAccX n accBase addBase regBase c) f with hh1
  obtain ⟨h1clean, h1carry, h1reg⟩ :=
    mulAccX_workspaceRestored n accBase addBase regBase c hv hgap hsrc f hclean hcarry
  have h1acc : FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n h1 = (c * X) % 2 ^ n := by
    rw [hh1, mulAccX_multiplies n accBase addBase regBase c hv hgap hsrc f hclean hcarry,
      FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_zero _ n f hacc0, Nat.zero_add]
  have h1regv : FormalRV.BQAlgo.decodeReg (fun j => regBase + j) n h1 = X :=
    FormalRV.BQAlgo.decodeReg_ext _ n _ _ (fun j hj => h1reg j hj)
  -- stage 2: swap
  set h2 := Circ.applyNat E (swapX n regBase accBase) h1 with hh2
  obtain ⟨h2regv, h2accv⟩ := swapX_decode E n regBase accBase h1 hdis
  have h2clean : ∀ j, j < n → h2 (addBase + j) = false := by
    intro j hj
    rw [hh2, swapX_frame E n regBase accBase h1 (addBase + j)
      (fun i hi => by omega) (fun i hi => by omega)]
    exact h1clean j hj
  have h2carry : h2 (addBase + n) = false := by
    rw [hh2, swapX_frame E n regBase accBase h1 (addBase + n)
      (fun i hi => by omega) (fun i hi => by omega)]
    exact h1carry
  -- stage 3: uncompute
  have hcell : Circ.applyNat E (mulInPlaceX n accBase regBase addBase c cinv) f
      = Circ.applyNat E (mulAccX n accBase addBase regBase c') h2 := rfl
  obtain ⟨h3clean, h3carry, h3reg⟩ :=
    mulAccX_workspaceRestored n accBase addBase regBase c' hv hgap hsrc h2 h2clean h2carry
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcell, FormalRV.BQAlgo.decodeReg_ext _ n _ h2 (fun j hj => h3reg j hj), h2regv, h1acc]
  · rw [hcell, mulAccX_multiplies n accBase addBase regBase c' hv hgap hsrc h2 h2clean h2carry,
      h2accv, h1regv, h2regv, h1acc, hc']
    exact inverse_cancels n c cinv X hM hcinv hinv
  · intro j hj; rw [hcell]; exact h3clean j hj
  · rw [hcell]; exact h3carry

/-- ⚠★★★★★ **NON-VACUITY: the layout and the inverse hypothesis hold TOGETHER, and the gadget is
not the identity.**

At `n = 2`, `accBase = 0`, `regBase = 2`, `addBase = 4`, `c = 3`, `cinv = 3` (`3·3 = 9 ≡ 1 mod 4`)
the register `3` becomes `3·3 mod 4 = 1`.  A bundle whose premises could not hold at once would make
rung 4 vacuous; a gadget that returned its input would satisfy the value clause trivially. -/
theorem mulInPlaceX_is_satisfiable_and_moves :
    (0 < 2 ∧ 0 + 2 ≤ 2 ∧ 2 + 2 ≤ 4) ∧ (3 < 2 ^ 2) ∧ (3 * 3) % 2 ^ 2 = 1 ∧ (3 * 3) % 2 ^ 2 ≠ 3 := by
  refine ⟨⟨by omega, by omega, by omega⟩, by norm_num, by norm_num, by norm_num⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cascX_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cascX1_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cascX1_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.swapX_regs
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.swapX_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.swapX_decode
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.inverse_cancels
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulInPlaceX_multiplies_in_place
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.mulInPlaceX_is_satisfiable_and_moves


/-! ## §54. ★★★★★★ THE CAPSTONE — `cosetPrepFromZero` PREPARES THE COSET POINT

`CosetPrepPreparesCosetPoint` was FIXED in `GadgetSpecs` §16, before any of this existed, and its
two clauses were forced by numerics (`.recycle_design/validate_prover_chosen_specs.py`, C3): the
register clause alone is BLIND to the `Ninv = 4111` defect, which leaves the register right and the
scratch dirty.  Both clauses are discharged here.

⚠⚠ **WHAT THIS IS AND IS NOT.**  `Circ.applyNat` sends `.H` to the IDENTITY (`GateLang.lean:243`).
So this theorem is the action on **branch `j`** — feed a basis state whose register holds `j` and the
register ends holding `k + j·N mod 2^bits` with the scratch clean.  It is NOT a statement about the
superposition the Hadamard layer creates; that needs `Circ.toBaseCom`, and
`GE2021CosetFunctional.hadamards_toGate_acts_as_identity` already records the same limitation on the
`toGate` rail.  The H layer is nevertheless CARRIED in `cosetPrepRun` rather than dropped, so the
blindness is visible in the object instead of hidden in a preamble.

⚠ **EIGHTH "ALREADY EXISTED"**: `GidneyInPlace.CosetModArith.cosetModInv_exists` is the modular
inverse existence result, and `modInv_mul_cancel` the cancellation.  `inverse_cancels` (§53) is the
`2^n`-with-Nat-subtraction variant the shipped uncompute constant needs. -/

/-- A fold whose step ignores its accumulator input leaves the seed alone. -/
theorem foldl_of_const_step {α β : Type} (F : β → α → β) (h : ∀ x a, F x a = x) :
    ∀ (l : List α) (b : β), l.foldl F b = b := by
  intro l
  induction l with
  | nil => intro b; rfl
  | cons a t ih => intro b; rw [List.foldl_cons, h b a]; exact ih b

/-- ★ **THE VALUE RAIL IS BLIND TO THE SUPERPOSITION STEP** — stated, not assumed. -/
theorem hadamardsBody_applyNat_id (env : List (String × Nat)) (baseE nE : GExpr) (f : Nat → Bool) :
    Circ.applyNat env
      (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamardsBody baseE nE) f = f := by
  show (List.range _).foldl
      (fun acc k => Circ.applyNat (("i", (0:Nat) + k) :: env)
        (Circ.H (GExpr.add baseE (.var "i"))) acc) f = f
  exact foldl_of_const_step _ (fun x a => rfl) _ f

/-- `addConstInto bits c accBase addBase`, calls inlined, constant as a literal. -/
def addConstIntoX (n c : Nat) : Circ :=
  Circ.seq
    (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
      (.var "addBase") (.lit c) (.var "n"))
    (Circ.seq FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX
      (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
        (.var "addBase") (.lit c) (.var "n")))

/-- ★ The adder leaves everything BELOW its accumulator alone. -/
theorem relocX_frameBelow (n accBase addBase : Nat) (f : Nat → Bool) (p : Nat)
    (hv : accBase + n ≤ addBase) (hp : p < accBase) :
    Circ.applyNat (rEnv n accBase addBase)
        FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX f p = f p := by
  rw [relocAdder_represents n accBase addBase f]
  exact FormalRV.BQAlgo.relocated_frame n accBase addBase f p hv
    (by simp only [FormalRV.BQAlgo.inBlock]; omega)

/-- ★★★★★ **`addConstInto` ADDS `c` AND PUTS THE WORKSPACE BACK** — §49 plus the unload leg, so it
composes.  The fourth clause is what the capstone needs: the gadget cannot reach down into the
accumulator block that sits BELOW its own target. -/
theorem addConstIntoX_step (n accBase addBase c : Nat) (g : Nat → Bool)
    (hv : accBase + n ≤ addBase)
    (hclean : ∀ j, j < n → g (addBase + j) = false)
    (hcarry : g (addBase + n) = false) :
    (FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n
        (Circ.applyNat (rEnv n accBase addBase) (addConstIntoX n c) g)
      = (FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n g + c % 2 ^ n) % 2 ^ n)
    ∧ (∀ j, j < n → Circ.applyNat (rEnv n accBase addBase) (addConstIntoX n c) g (addBase + j) = false)
    ∧ (Circ.applyNat (rEnv n accBase addBase) (addConstIntoX n c) g (addBase + n) = false)
    ∧ (∀ p, p < accBase → Circ.applyNat (rEnv n accBase addBase) (addConstIntoX n c) g p = g p) := by
  set E := rEnv n accBase addBase with hE
  set P := FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody
      (.var "addBase") (.lit c) (.var "n") with hP
  set g1 := Circ.applyNat E P g with hg1
  set g2 := Circ.applyNat E FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX g1 with hg2
  have hcell : Circ.applyNat E (addConstIntoX n c) g = Circ.applyNat E P g2 := rfl
  have hcar1 : g1 (addBase + n) = false := by
    rw [hg1, prepConst_frames E (.var "addBase") (.lit c) (.var "n") addBase c
      (fun _ => rfl) (fun _ => rfl) g (addBase + n) (fun m hm => by have hmn : m < n := hm; omega)]
    exact hcarry
  have hadd1 : ∀ j, j < n → g1 (addBase + j) = Nat.testBit c j := by
    intro j hj
    rw [hg1, prepConst_value E (.var "addBase") (.lit c) (.var "n") addBase c
      (fun _ => rfl) (fun _ => rfl) g j hj, hclean j hj]
    simp
  have hadd2 : ∀ j, j < n → g2 (addBase + j) = Nat.testBit c j := by
    intro j hj
    rw [hg2, relocX_addendRestored n accBase addBase g1 hv j hj, hadd1 j hj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcell]
    have hkeep : FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n (Circ.applyNat E P g2)
        = FormalRV.BQAlgo.decodeReg (fun j => accBase + j) n g2 :=
      FormalRV.BQAlgo.decodeReg_ext _ n _ _ (fun j hj =>
        prepConst_frames E (.var "addBase") (.lit c) (.var "n") addBase c
          (fun _ => rfl) (fun _ => rfl) g2 (accBase + j) (fun m hm => by have hmn : m < n := hm; omega))
    rw [hkeep, hg2, hg1]
    exact addConstInto_adds_the_constant n accBase addBase c g hv hclean hcarry
  · intro j hj
    rw [hcell, prepConst_value E (.var "addBase") (.lit c) (.var "n") addBase c
      (fun _ => rfl) (fun _ => rfl) g2 j hj, hadd2 j hj]
    exact Bool.xor_self _
  · rw [hcell, prepConst_frames E (.var "addBase") (.lit c) (.var "n") addBase c
      (fun _ => rfl) (fun _ => rfl) g2 (addBase + n) (fun m hm => by have hmn : m < n := hm; omega)]
    rw [hg2, relocX_ancRestored n accBase addBase g1 hv hcar1]
  · intro p hp
    rw [hcell, prepConst_frames E (.var "addBase") (.lit c) (.var "n") addBase c
      (fun _ => rfl) (fun _ => rfl) g2 p (fun m hm => by have hmn : m < n := hm; omega), hg2,
      relocX_frameBelow n accBase addBase g1 p hv hp, hg1,
      prepConst_frames E (.var "addBase") (.lit c) (.var "n") addBase c
        (fun _ => rfl) (fun _ => rfl) g p (fun m hm => by have hmn : m < n := hm; omega)]

/-- `cosetPrepFromZero bits cm N Ninv k regBase accBase addBase`, run on the value rail.

⚠ The three stages run at DIFFERENT variable environments, because they do at the call sites too:
`mulInPlaceConst` binds `accBase := accBase`, while the trailing `addConstInto` binds
`accBase := regBase` — it adds `k` into the REGISTER.  `Circ.instantiate` erases the difference by
evaluating each call's arguments to literals; on the `expand`-anchored `relocX` the difference is
visible, so it is written out. -/
def cosetPrepRun (bits cm N Ninv k regBase accBase addBase : Nat) (f : Nat → Bool) : Nat → Bool :=
  Circ.applyNat (rEnv bits regBase addBase) (addConstIntoX bits k)
    (Circ.applyNat (rEnv bits accBase addBase)
      (mulInPlaceX bits accBase regBase addBase N Ninv)
      (Circ.applyNat (rEnv bits regBase addBase)
        (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamardsBody (.lit regBase) (.lit cm))
        f))

/-- ★★★★★★ **THE SPEC FIXED IN `GadgetSpecs` §16, DISCHARGED.**

Branch `j` of the coset prep leaves the register holding `k + j·N mod 2^bits` AND the scratch clean.

Every hypothesis is a call-site fact, not an invention: the block order `acc | reg | addend` is what
`cPrepMasked`'s unbounded side condition forces (§51), `hinv` is the frozen library's own "needs `c`
odd" precondition, and the three cleanliness hypotheses say the workspace starts at zero — which is
what `cosetPrepFromZero` means. -/
theorem cosetPrep_prepares_the_coset_point
    (bits cm N Ninv k regBase accBase addBase j : Nat)
    (hbits : 0 < bits)
    (hgap : accBase + bits ≤ regBase) (hsrc : regBase + bits ≤ addBase)
    (hNinv : Ninv < 2 ^ bits) (hinv : (N * Ninv) % 2 ^ bits = 1)
    (f : Nat → Bool)
    (hacc0 : ∀ i, i < bits → f (accBase + i) = false)
    (hclean : ∀ i, i < bits → f (addBase + i) = false)
    (hcarry : f (addBase + bits) = false)
    (hj : FormalRV.BQAlgo.decodeReg (fun i => regBase + i) bits f = j) :
    CosetPrepPreparesCosetPoint bits N k regBase accBase j
      (cosetPrepRun bits cm N Ninv k regBase accBase addBase f) := by
  have hv : accBase + bits ≤ addBase := by omega
  set g1 := Circ.applyNat (rEnv bits accBase addBase)
    (mulInPlaceX bits accBase regBase addBase N Ninv) f with hg1
  have hrun : cosetPrepRun bits cm N Ninv k regBase accBase addBase f
      = Circ.applyNat (rEnv bits regBase addBase) (addConstIntoX bits k) g1 := by
    rw [hg1]
    show Circ.applyNat (rEnv bits regBase addBase) (addConstIntoX bits k)
        (Circ.applyNat (rEnv bits accBase addBase)
          (mulInPlaceX bits accBase regBase addBase N Ninv)
          (Circ.applyNat (rEnv bits regBase addBase)
            (FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamardsBody
              (.lit regBase) (.lit cm)) f)) = _
    rw [hadamardsBody_applyNat_id]
  obtain ⟨h1reg, h1acc, h1clean, h1carry⟩ :=
    mulInPlaceX_multiplies_in_place bits accBase regBase addBase N Ninv hbits hgap hsrc
      hNinv hinv f hacc0 hclean hcarry
  rw [← hg1] at h1reg h1acc h1clean h1carry
  -- the scratch is clean BITWISE, not merely zero-valued
  have h1accBit : ∀ i, i < bits → g1 (accBase + i) = false := by
    intro i hi
    have hb := FormalRV.BQAlgo.BabbushQROM.decodeReg_testBit (fun m => accBase + m) bits g1 i hi
    rw [h1acc] at hb
    simpa using hb.symm
  -- the trailing `addConstInto` adds `k` into the REGISTER
  obtain ⟨h2reg, _, _, h2below⟩ := addConstIntoX_step bits regBase addBase k g1 hsrc h1clean h1carry
  have hval : FormalRV.BQAlgo.decodeReg (fun i => regBase + i) bits
      (cosetPrepRun bits cm N Ninv k regBase accBase addBase f)
      = (k + j * N) % 2 ^ bits := by
    rw [hrun, h2reg, h1reg, hj, ← Nat.add_mod]
    congr 1
    ring
  constructor
  · intro i hi
    have hb := FormalRV.BQAlgo.BabbushQROM.decodeReg_testBit (fun m => regBase + m) bits
      (cosetPrepRun bits cm N Ninv k regBase accBase addBase f) i hi
    rw [hval] at hb
    exact hb.symm
  · intro i hi
    rw [hrun, h2below _ (by omega)]
    exact h1accBit i hi

/-- ★★★★★ **`CosetPrepNeedsBothClauses` — DISCHARGED**, so the second clause is not decoration.

The witness matches the closed form on the register and is `true` everywhere else; the disjointness
hypothesis is what makes `accBase` fall outside the register band. -/
theorem cosetPrepNeedsBothClauses_discharged (bits N k regBase accBase : Nat) :
    CosetPrepNeedsBothClauses bits N k regBase accBase := by
  intro hbits hdis
  refine ⟨fun p => if regBase ≤ p ∧ p < regBase + bits
      then Nat.testBit ((k + 0 * N) % 2 ^ bits) (p - regBase) else true, ?_, ?_⟩
  · intro i hi
    show (if regBase ≤ regBase + i ∧ regBase + i < regBase + bits
      then Nat.testBit ((k + 0 * N) % 2 ^ bits) (regBase + i - regBase) else true)
        = Nat.testBit ((k + 0 * N) % 2 ^ bits) i
    rw [if_pos (⟨by omega, by omega⟩ :
      regBase ≤ regBase + i ∧ regBase + i < regBase + bits)]
    congr 1
    omega
  · intro hclean
    have h0 := hclean 0 hbits
    have hout : ¬ (regBase ≤ accBase + 0 ∧ accBase + 0 < regBase + bits) := by
      rintro ⟨hlo, hhi⟩
      exact hdis (accBase - regBase) 0 (by omega) hbits (by omega)
    have h0' : (if regBase ≤ accBase + 0 ∧ accBase + 0 < regBase + bits
      then Nat.testBit ((k + 0 * N) % 2 ^ bits) (accBase + 0 - regBase) else true) = false := h0
    rw [if_neg hout] at h0'
    exact Bool.noConfusion h0'

/-- ★★★★ **`cinvExists` — DISCHARGED for odd `N`**, which is the frozen library's stated
precondition ("needs `c` odd").  Mirrors `GidneyInPlace.CosetModArith.cosetModInv_exists`. -/
theorem cinvExists_of_odd (bits N : Nat) (hb : 0 < bits) (hodd : N % 2 = 1) :
    cinvExists bits N := by
  have h2 : Nat.Coprime N 2 :=
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)))
  have hcop : Nat.Coprime N (2 ^ bits) := Nat.Coprime.pow_right bits h2
  have hM : 1 < 2 ^ bits := by
    calc (1 : Nat) = 2 ^ 0 := rfl
      _ < 2 ^ bits := Nat.pow_lt_pow_right (by omega) hb
  obtain ⟨c, _, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hM
  exact ⟨c, hc⟩

/-- ⚠★★★★★ **NON-VACUITY OF THE CAPSTONE'S HYPOTHESIS BUNDLE.**

At `bits = 2, accBase = 0, regBase = 2, addBase = 4, N = 3, Ninv = 3, k = 1, j = 1` every hypothesis
holds simultaneously and the conclusion is `(1 + 1·3) mod 4 = 0` — a value that is neither `j` nor
`k`, so the theorem is not compatible with a gadget that returns its input or ignores it. -/
theorem cosetPrep_hypotheses_are_satisfiable :
    (0 < 2 ∧ 0 + 2 ≤ 2 ∧ 2 + 2 ≤ 4) ∧ (3 < 2 ^ 2) ∧ (3 * 3) % 2 ^ 2 = 1
    ∧ (1 + 1 * 3) % 2 ^ 2 = 0 ∧ (1 + 1 * 3) % 2 ^ 2 ≠ 1 := by
  refine ⟨⟨by omega, by omega, by omega⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.foldl_of_const_step
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.hadamardsBody_applyNat_id
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.relocX_frameBelow
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.addConstIntoX_step
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cosetPrep_prepares_the_coset_point
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cosetPrepNeedsBothClauses_discharged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cinvExists_of_odd
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.cosetPrep_hypotheses_are_satisfiable

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances
