import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Inline
import FormalRV.Core.UComUnitary
import FormalRV.Shor.ProgramAdapters.BaseComFold
import FormalRV.Shor.ProgramAdapters.BaseComCPTP
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComCPTP
import FormalRV.Shor.ProgramAdapters.BandMarginal
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMeasuredRailBridge
import FormalRV.Verifier.ProofGate

/-!
# The measured releases of the frozen Gidney-2025 program, on the density rail

`Inline.lean` §56 collapses 62 extracted gadgets to conjugation by a single reversible `Gate`, and
its own negative control records what that CANNOT reach:

    #guard !straightLine (Circ.expand envD 9 (g25Body "mxDescending"))

That refusal is correct.  An X-basis measured release is not conjugation by a unitary — it is a
genuinely irreversible channel — so no amount of straight-line machinery will produce its content.
This module supplies that content, and it does so by REUSING the GE2021 release theory rather than
rebuilding it.

## The whole gap was a `skip`

`GE2021UnlookupMeasuredRelease` proves that

    measStep q body  =  H q ⨾ measure q q ⨾ cif q (body ⨾ X q)

is `measBitUncompute` — the object `MeasuredLookupUncompute`'s coherence theorems are stated about.
Gidney's release cell is the same circuit with an EMPTY correction:

    mxDescending cell  =  H q ⨾ Circ.mz q
                       =  H q ⨾ measure q q ⨾ cif q (       X q)
    measStep q skip    =  H q ⨾ measure q q ⨾ cif q (skip ⨾ X q)

so the two differ only by a `skip ⨾ -`, which `c_cskip_useq` kills definitionally, and by the choice
of the unitary the empty correction realises — which is `BaseUCom.ID`.

⚠ **Scope.**  This gives the release cells their CHANNEL, at ∀ width and ∀ index expression.  It does
not discharge the phase hypothesis `hP` of the coherence theorems (for the empty correction there is
nothing to discharge, but for `powerProductRelease`'s `CZ` correction there is), and it says nothing
about the value-level story, which is `Inline.lean` §14's `foldl_mz_all_released`.
-/

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Release

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.MeasuredLookupUncompute (measBitUncompute)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease
  (measStep measStep_c_equiv_measBitUncompute_of_equiv measStep_c_equiv_measBitUncompute)

set_option autoImplicit false

/-! ## §1. THE EMPTY CORRECTION IS A UNITARY

`measStep_c_equiv_measBitUncompute_of_equiv` needs the correction to be `c_equiv` to some
`Com.embedU P`.  For an uncorrected release the correction is `Com.cskip`, and the `P` that realises
it is `BaseUCom.ID`.  ★ The `q < dim` side condition is real: off the register `uc_eval` of `ID` is
not the identity matrix, so this is not a vacuous identification. -/

/-- `cskip` and `ID q` are the same channel — the empty correction, as a unitary. -/
theorem cskip_c_equiv_embedU_ID (dim q : Nat) (hq : q < dim) :
    c_equiv (Com.cskip : BaseCom dim) (Com.embedU (BaseUCom.ID q)) :=
  c_equiv_sym
    (c_equiv_trans (c_equiv_sym (c_useq_cskip (Com.embedU (BaseUCom.ID q))))
      (c_equiv_useq_embedU_ID_l q hq Com.cskip))

/-! ## §2. THE RELEASE CELL AND ITS CHANNEL

`Circ.mz q = .seq (.measure q q) (.cif q (.X q))` (`FormalRV/Shor/Program/GateLang.lean:209`), so the
cell that `mxDescending`, `gidneyModAddBack` and every other uncorrected release is built from is
`H q ⨾ mz q`.  We name it, lower it explicitly, and identify the result. -/

/-- The uncorrected measured release: X-basis measure, reset on outcome `1`. -/
def mxCell (q : GExpr) : Circ := Circ.seq (Circ.H q) (Circ.mz q)

/-- ★ The cell as it actually appears in the frozen program — `mxDescending`'s loop body is this at
its descending index expression. -/
theorem mxDescending_cell_is_mxCell (e : GExpr) :
    Circ.seq (Circ.H e) (Circ.mz e) = mxCell e := rfl

/-- The cell's channel, as one explicit `BaseCom` term. -/
noncomputable def mxChan (dim j : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H j))
    (Com.useq (BaseCom.measure j)
      (Com.meas j (Com.embedU (BaseUCom.X j)) Com.cskip))

/-- **★★★ THE LOWERING.**  Explicit, so §2's identification is about the real image of
`Circ.toBaseCom` and not a hand-written lookalike — the same discipline as `measStep_toBaseCom`. -/
theorem mxCell_toBaseCom (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (q : GExpr) :
    (mxCell q).toBaseCom aenv dim env off = some (mxChan dim (off + q.eval env aenv)) := rfl

/-- ★ …in particular the release cell LOWERS AT ALL, which is what `Inline.lean` §54 needed the
`.H` arm of `lowerReady` for. -/
theorem mxCell_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (q : GExpr) :
    ((mxCell q).toBaseCom aenv dim env off).isSome = true := by
  rw [mxCell_toBaseCom]; rfl

/-- ★★ The cell is `measStep` at the empty correction, up to the `skip ⨾ -` that separates the two
terms.  `c_cskip_useq` is definitional, so the channels coincide by `rfl` — the "term mismatch" that
blocked this route was never a semantic one. -/
theorem mxChan_c_equiv_measStep_skip (dim j : Nat) :
    c_equiv (mxChan dim j)
      (Com.useq (Com.embedU (BaseUCom.H j))
        (Com.useq (BaseCom.measure j)
          (Com.meas j (Com.useq Com.cskip (Com.embedU (BaseUCom.X j))) Com.cskip))) := rfl

/-- **★★★★★ THE UNCORRECTED RELEASE IS `measBitUncompute`.**

The frozen program's release cell is, on the density rail, exactly the object the GE2021 coherence
theorems are stated about, with the identity as its correction.

⇒ `measWordUncompute_perfect` and `coherentClearWord_qrom` now apply to Gidney's SHIPPED release
cell, not to a lookalike. -/
theorem mxChan_c_equiv_measBitUncompute (dim j : Nat) (hj : j < dim) :
    c_equiv (mxChan dim j) (measBitUncompute dim j (BaseUCom.ID j)) := by
  obtain ⟨C, hC, hEq⟩ :=
    measStep_c_equiv_measBitUncompute_of_equiv [] dim [] j (GExpr.lit 0) Circ.skip
      (BaseUCom.ID j) Com.cskip rfl (cskip_c_equiv_embedU_ID dim j hj)
  have hC' : (measStep (GExpr.lit 0) Circ.skip).toBaseCom [] dim [] j
      = some (Com.useq (Com.embedU (BaseUCom.H j))
          (Com.useq (BaseCom.measure j)
            (Com.meas j (Com.useq Com.cskip (Com.embedU (BaseUCom.X j))) Com.cskip))) := rfl
  rw [hC'] at hC
  have hCval := Option.some.inj hC
  rw [← hCval] at hEq
  exact c_equiv_trans (mxChan_c_equiv_measStep_skip dim j) hEq

/-- **★★★★ THE CELL, END TO END.**  From the syntactic cell in the frozen program to the coherence
object, at ∀ width, ∀ environment and ∀ index expression. -/
theorem mxCell_c_equiv_measBitUncompute (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (q : GExpr) (hj : off + q.eval env aenv < dim) :
    ∃ C, (mxCell q).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (measBitUncompute dim (off + q.eval env aenv)
          (BaseUCom.ID (off + q.eval env aenv))) :=
  ⟨_, mxCell_toBaseCom aenv dim env off q, mxChan_c_equiv_measBitUncompute dim _ hj⟩

/-! ## §2b. ★★★★★★ THE RELEASE CELL'S CHANNEL ON A **GENERAL** `ρ` — the M3 obligation

Everything above identifies the cell with a coherence OBJECT (`measBitUncompute` at the identity
correction).  ⚠ That identification is true but content-free at `P = ID`: `uc_eval (ID j) = 1` forces
`measBitUncompute_perfect`'s phase predicate to be constantly `false`, which forces the released bit
to be ALREADY `|0⟩` on the whole support — not the shipped regime, where the flag is a copy of a live
value bit.

§2b gives the statement that is NOT degenerate: an unconditional Kraus form for the cell's channel,
on an ARBITRARY density matrix, with no hypothesis about the state at all.

    c_eval (mxChan dim j) ρ  =  K₋ ρ K₋ᴴ  +  K₊ ρ K₊ᴴ,
       K₊ = P₀ · H        (outcome `+`: no correction)
       K₋ = X · P₁ · H    (outcome `−`: the reset fires)

⚠ THEOREM vs INTERPRETATION, kept apart.  The THEOREM is the displayed Kraus equation and nothing
more.  The reading "an X-basis measure-and-reset" is an INTERPRETATION of it: both Kraus operators do
land in the `|0⟩` subspace of wire `j` (`K₊` through `P₀`, `K₋` through `X·P₁`), so the reset is
visible in the statement — but "the reduced state of wire `j` afterwards is `|0⟩⟨0|`" is checked only
NUMERICALLY below, not proved here.

★ THE COMPLETENESS RELATION `K₊ᴴK₊ + K₋ᴴK₋ = 1` IS PROVED BELOW (`mxChan_kraus_complete`), so the
equation does certify a genuine (trace-preserving) channel.  ⚠ Note it needs `j < dim`, which
`mxChan_kraus` itself does NOT — the completeness half is where the wire bound is spent, because
`proj_true_add_proj_false` is the only step that needs it.

★ VALIDATED NUMERICALLY BEFORE BEING PROVED (`.recycle_design/validate_ff_release_channel.py`,
EXP 3): the identity was checked against a direct density-matrix simulation of `c_eval` on five
random `ρ`, and the reduced state of wire `j` afterwards was confirmed to be exactly `|0⟩⟨0|`.

⚠ WHY NO POSITIVITY OR PHASE CLAIM IS MADE.  This is an equation between superoperators.  It does
NOT say the vent's correction is right, and it is not a probability statement.  What it does give is
the first statement about a release cell that survives a general `ρ` — the diagonal column
(`pureOf → pureOf`) provably cannot (`CircMeasuredRailBridge` `:147-152`).

★ The proof needs no `projᴴ = proj`: the middle `BaseCom.measure` is absorbed by
`proj_mul_proj` / `proj_mul_proj_ne`, and the daggers recombine through `conjTranspose_mul`. -/

/-- The `+`-branch Kraus operator: measure X-basis, no correction. -/
noncomputable def kPlus (dim j : Nat) : Square dim :=
  BaseUCom.proj j dim false * uc_eval (BaseUCom.H j : BaseUCom dim)

/-- The `−`-branch Kraus operator: measure X-basis, then the reset `X` fires. -/
noncomputable def kMinus (dim j : Nat) : Square dim :=
  uc_eval (BaseUCom.X j : BaseUCom dim) * BaseUCom.proj j dim true
    * uc_eval (BaseUCom.H j : BaseUCom dim)

/-- **★★★★★★ THE RELEASE CELL IS AN X-BASIS MEASURE-AND-RESET, ON ANY `ρ`.** -/
theorem mxChan_kraus (dim j : Nat) (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    c_eval (mxChan dim j) ρ
      = kMinus dim j * ρ * (kMinus dim j).conjTranspose
        + kPlus dim j * ρ * (kPlus dim j).conjTranspose := by
  have hP1 := BaseUCom.proj_mul_proj j dim true
  have hP0 := BaseUCom.proj_mul_proj j dim false
  have h10 := BaseUCom.proj_mul_proj_ne j dim true false (by simp)
  have h01 := BaseUCom.proj_mul_proj_ne j dim false true (by simp)
  -- daggers of the idempotents, obtained WITHOUT `projᴴ = proj`
  have hP1' : (BaseUCom.proj j dim true).conjTranspose * (BaseUCom.proj j dim true).conjTranspose
      = (BaseUCom.proj j dim true).conjTranspose := by
    rw [← Matrix.conjTranspose_mul, hP1]
  have hP0' : (BaseUCom.proj j dim false).conjTranspose * (BaseUCom.proj j dim false).conjTranspose
      = (BaseUCom.proj j dim false).conjTranspose := by
    rw [← Matrix.conjTranspose_mul, hP0]
  -- ⚠ `simp` right-associates every product, so `P * P = P` can never fire on `P * (P * Z)`.
  --   The absorption facts have to be stated in the ASSOCIATED form the normaliser leaves behind.
  have a11 : ∀ Z, BaseUCom.proj j dim true * (BaseUCom.proj j dim true * Z)
      = BaseUCom.proj j dim true * Z := fun Z => by rw [← Matrix.mul_assoc, hP1]
  have a00 : ∀ Z, BaseUCom.proj j dim false * (BaseUCom.proj j dim false * Z)
      = BaseUCom.proj j dim false * Z := fun Z => by rw [← Matrix.mul_assoc, hP0]
  have a10 : ∀ Z, BaseUCom.proj j dim true * (BaseUCom.proj j dim false * Z) = 0 :=
    fun Z => by rw [← Matrix.mul_assoc, h10, Matrix.zero_mul]
  have a01 : ∀ Z, BaseUCom.proj j dim false * (BaseUCom.proj j dim true * Z) = 0 :=
    fun Z => by rw [← Matrix.mul_assoc, h01, Matrix.zero_mul]
  simp only [mxChan, kPlus, kMinus, c_eval, BaseCom.measure, Matrix.conjTranspose_mul,
    Matrix.mul_add, Matrix.mul_assoc,
    a11, a00, a10, a01, hP1', hP0', add_zero, zero_add]

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxChan_kraus

/-- The computational projectors are self-adjoint.  Stated here because the repo only ever had this
    as a `have` inside two other proofs (`DensityPtrace:274`, `UComUnitary:99`). -/
theorem proj_conjTranspose (q dim : Nat) (b : Bool) :
    (BaseUCom.proj q dim b).conjTranspose = BaseUCom.proj q dim b := by
  show (pad_u dim q (BaseUCom.bool_to_matrix b)).conjTranspose = _
  rw [pad_u_conjTranspose]
  congr 1
  cases b
  · show (proj0 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = proj0
    ext a c; fin_cases a <;> fin_cases c <;> simp [proj0, Matrix.conjTranspose_apply]
  · show (proj1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = proj1
    ext a c; fin_cases a <;> fin_cases c <;> simp [proj1, Matrix.conjTranspose_apply]

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.proj_conjTranspose

/-- **★★★★★★ KRAUS COMPLETENESS — so `mxChan_kraus` really does exhibit a CHANNEL.**

`K₊ᴴK₊ + K₋ᴴK₋ = Hᴴ(P₀ + P₁)H = HᴴH = 1`.  With `mxChan_kraus` this says the release cell is a
trace-preserving completely-positive map presented in Kraus form — not merely that some two-term sum
happens to equal the channel.

⚠ `j < dim` IS load-bearing here and only here: it is what `proj_true_add_proj_false` needs.  Without
it `P₀ + P₁` is not the identity and the relation fails.

★ VALIDATED NUMERICALLY FIRST (`validate_ff_release_channel.py` EXP 5): the relation was checked at
four `(dim, j)` pairs to 2.2e-16, WITH an attributable negative control — keeping only the `K₊`
branch gives `‖K₊ᴴK₊ − 1‖ = 0.5`, so both branches are load-bearing rather than one dominating. -/
theorem mxChan_kraus_complete (dim j : Nat) (hj : j < dim) :
    (kPlus dim j).conjTranspose * kPlus dim j
        + (kMinus dim j).conjTranspose * kMinus dim j
      = (1 : Square dim) := by
  have hH : (uc_eval (BaseUCom.H j : BaseUCom dim)).conjTranspose
      * uc_eval (BaseUCom.H j : BaseUCom dim) = 1 :=
    uc_eval_unitary_of_wellTyped _ (BaseUCom.H_well_typed j hj)
  have hX : (uc_eval (BaseUCom.X j : BaseUCom dim)).conjTranspose
      * uc_eval (BaseUCom.X j : BaseUCom dim) = 1 :=
    uc_eval_unitary_of_wellTyped _ (BaseUCom.X_well_typed j hj)
  have hp0 := proj_conjTranspose j dim false
  have hp1 := proj_conjTranspose j dim true
  have e0 := BaseUCom.proj_mul_proj j dim false
  have e1 := BaseUCom.proj_mul_proj j dim true
  have hsum := BaseUCom.proj_true_add_proj_false j dim hj
  -- K₊ᴴK₊ = Hᴴ P₀ H   and   K₋ᴴK₋ = Hᴴ P₁ H
  have kp : (kPlus dim j).conjTranspose * kPlus dim j
      = (uc_eval (BaseUCom.H j : BaseUCom dim)).conjTranspose
        * (BaseUCom.proj j dim false * uc_eval (BaseUCom.H j : BaseUCom dim)) := by
    simp only [kPlus, Matrix.conjTranspose_mul, hp0, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (BaseUCom.proj j dim false) (BaseUCom.proj j dim false), e0]
  have km : (kMinus dim j).conjTranspose * kMinus dim j
      = (uc_eval (BaseUCom.H j : BaseUCom dim)).conjTranspose
        * (BaseUCom.proj j dim true * uc_eval (BaseUCom.H j : BaseUCom dim)) := by
    simp only [kMinus, Matrix.conjTranspose_mul, hp1, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (uc_eval (BaseUCom.X j : BaseUCom dim)).conjTranspose, hX,
      Matrix.one_mul, ← Matrix.mul_assoc (BaseUCom.proj j dim true) (BaseUCom.proj j dim true), e1]
  rw [kp, km, ← Matrix.mul_add, ← Matrix.add_mul, add_comm (BaseUCom.proj j dim false),
    hsum, Matrix.one_mul, hH]

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxChan_kraus_complete

/-! ## §2c. ★★★★★★ THE **CORRECTED** RELEASE CELL — an arbitrary fixup unitary

§2b handles `mxCell = H ⨾ mz`, the UNCORRECTED family.  `powerProductRelease`
(`GidneyPrograms.lean:439-452`) uses the CORRECTED one: on outcome 1 it fires a `CZ` fixup before
the reset.  Rather than duplicate §2b for that one gadget, §2c does it for an ARBITRARY correction
`U`, so both families — and the vent's fixups, and any future correction — are one theorem.

    c_eval (mxCorrChan dim j U) ρ = K₋ ρ K₋ᴴ + K₊ ρ K₊ᴴ,
        K₊ = P₀ · H            (outcome `+`: no correction)
        K₋ = X · U · P₁ · H    (outcome `−`: fixup `U`, then the reset)

★ `U := BaseUCom.ID j` recovers §2b's uncorrected form, so this is a strict generalisation.
★ The proof is §2b's, with one extra factor — the same "state absorption facts in ASSOCIATED form"
  discipline, because `simp` right-associates and `P * P = P` never fires on `P * (P * Z)`. -/

/-- The corrected release cell's channel: measure in the X basis, apply `U`, reset. -/
noncomputable def mxCorrChan (dim j : Nat) (U : BaseUCom dim) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H j))
    (Com.useq (BaseCom.measure j)
      (Com.meas j (Com.useq (Com.embedU U) (Com.embedU (BaseUCom.X j))) Com.cskip))

/-- The `−`-branch Kraus operator of the corrected cell: fixup `U`, then the reset `X`. -/
noncomputable def kMinusC (dim j : Nat) (U : BaseUCom dim) : Square dim :=
  uc_eval (BaseUCom.X j : BaseUCom dim) * uc_eval U * BaseUCom.proj j dim true
    * uc_eval (BaseUCom.H j : BaseUCom dim)

/-- **★★★★★★ THE CORRECTED RELEASE IS AN X-BASIS MEASURE–FIX–RESET, ON ANY `ρ`.** -/
theorem mxCorrChan_kraus (dim j : Nat) (U : BaseUCom dim)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    c_eval (mxCorrChan dim j U) ρ
      = kMinusC dim j U * ρ * (kMinusC dim j U).conjTranspose
        + kPlus dim j * ρ * (kPlus dim j).conjTranspose := by
  have hP1 := BaseUCom.proj_mul_proj j dim true
  have hP0 := BaseUCom.proj_mul_proj j dim false
  have h10 := BaseUCom.proj_mul_proj_ne j dim true false (by simp)
  have h01 := BaseUCom.proj_mul_proj_ne j dim false true (by simp)
  have hP1' : (BaseUCom.proj j dim true).conjTranspose * (BaseUCom.proj j dim true).conjTranspose
      = (BaseUCom.proj j dim true).conjTranspose := by rw [← Matrix.conjTranspose_mul, hP1]
  have hP0' : (BaseUCom.proj j dim false).conjTranspose * (BaseUCom.proj j dim false).conjTranspose
      = (BaseUCom.proj j dim false).conjTranspose := by rw [← Matrix.conjTranspose_mul, hP0]
  have a11 : ∀ Z, BaseUCom.proj j dim true * (BaseUCom.proj j dim true * Z)
      = BaseUCom.proj j dim true * Z := fun Z => by rw [← Matrix.mul_assoc, hP1]
  have a00 : ∀ Z, BaseUCom.proj j dim false * (BaseUCom.proj j dim false * Z)
      = BaseUCom.proj j dim false * Z := fun Z => by rw [← Matrix.mul_assoc, hP0]
  have a10 : ∀ Z, BaseUCom.proj j dim true * (BaseUCom.proj j dim false * Z) = 0 :=
    fun Z => by rw [← Matrix.mul_assoc, h10, Matrix.zero_mul]
  have a01 : ∀ Z, BaseUCom.proj j dim false * (BaseUCom.proj j dim true * Z) = 0 :=
    fun Z => by rw [← Matrix.mul_assoc, h01, Matrix.zero_mul]
  simp only [mxCorrChan, kPlus, kMinusC, c_eval, BaseCom.measure, Matrix.conjTranspose_mul,
    Matrix.mul_add, Matrix.mul_assoc,
    a11, a00, a10, a01, hP1', hP0', add_zero, zero_add]

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxCorrChan_kraus

/-- **★★★★★ COMPLETENESS FOR THE CORRECTED CELL** — so it too is a genuine channel.  `U` must be
    well-typed; the fixup's unitarity is exactly what makes the correction harmless to normalisation.

    `K₊ᴴK₊ + K₋ᴴK₋ = Hᴴ(P₀ + P₁)H = 1`, with `UᴴU = 1` and `XᴴX = 1` cancelling in the `−` branch. -/
theorem mxCorrChan_kraus_complete (dim j : Nat) (hj : j < dim) (U : BaseUCom dim)
    (hU : UCom.WellTyped dim U) :
    (kPlus dim j).conjTranspose * kPlus dim j
        + (kMinusC dim j U).conjTranspose * kMinusC dim j U
      = (1 : Square dim) := by
  have hH : (uc_eval (BaseUCom.H j : BaseUCom dim)).conjTranspose
      * uc_eval (BaseUCom.H j : BaseUCom dim) = 1 :=
    uc_eval_unitary_of_wellTyped _ (BaseUCom.H_well_typed j hj)
  have hX : (uc_eval (BaseUCom.X j : BaseUCom dim)).conjTranspose
      * uc_eval (BaseUCom.X j : BaseUCom dim) = 1 :=
    uc_eval_unitary_of_wellTyped _ (BaseUCom.X_well_typed j hj)
  have hUu : (uc_eval U).conjTranspose * uc_eval U = 1 := uc_eval_unitary_of_wellTyped U hU
  have hp0 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.proj_conjTranspose j dim false
  have hp1 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.proj_conjTranspose j dim true
  have e0 := BaseUCom.proj_mul_proj j dim false
  have e1 := BaseUCom.proj_mul_proj j dim true
  have hsum := BaseUCom.proj_true_add_proj_false j dim hj
  have kp : (kPlus dim j).conjTranspose * kPlus dim j
      = (uc_eval (BaseUCom.H j : BaseUCom dim)).conjTranspose
        * (BaseUCom.proj j dim false * uc_eval (BaseUCom.H j : BaseUCom dim)) := by
    simp only [kPlus, Matrix.conjTranspose_mul, hp0, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (BaseUCom.proj j dim false) (BaseUCom.proj j dim false), e0]
  have km : (kMinusC dim j U).conjTranspose * kMinusC dim j U
      = (uc_eval (BaseUCom.H j : BaseUCom dim)).conjTranspose
        * (BaseUCom.proj j dim true * uc_eval (BaseUCom.H j : BaseUCom dim)) := by
    simp only [kMinusC, Matrix.conjTranspose_mul, hp1, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (uc_eval (BaseUCom.X j : BaseUCom dim)).conjTranspose, hX,
      Matrix.one_mul, ← Matrix.mul_assoc (uc_eval U).conjTranspose, hUu, Matrix.one_mul,
      ← Matrix.mul_assoc (BaseUCom.proj j dim true) (BaseUCom.proj j dim true), e1]
  rw [kp, km, ← Matrix.mul_add, ← Matrix.add_mul, add_comm (BaseUCom.proj j dim false),
    hsum, Matrix.one_mul, hH]

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxCorrChan_kraus_complete

/-- ⚠★★★★ **CONTROL — §2c REALLY GENERALISES §2b.**  At the identity correction the corrected cell's
    Kraus operator IS the uncorrected one, so §2c is not a parallel development that happens to look
    similar: `mxChan_kraus` is its `U := ID` instance. -/
theorem kMinusC_ID_eq_kMinus (dim j : Nat) (hj : j < dim) :
    kMinusC dim j (BaseUCom.ID j) = kMinus dim j := by
  rw [kMinusC, kMinus, uc_eval_ID_eq_one hj, Matrix.mul_one]

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kMinusC_ID_eq_kMinus

/-! ## §3. THE LOOP — every release loop in the program, at ∀ width

`toBaseCom_forRange_foldl` (`CircBaseComBridge:171`) turns a per-`k` cell lowering into the whole
loop's, so composing the releases costs one application and no induction.

★ Parametric in the index expression, exactly as `Inline.lean` §26 learned to be: `mxDescending`
counts DOWN (`base + stride*(W-1-k)`) while other release loops count up, and a lemma pinned to one
of them would not reach the other. -/

/-- **★★★★ A RELEASE LOOP'S CHANNEL.**  Whatever the index expression, the loop lowers to the
`useq`-fold of the per-bit release channels at the indices that expression names. -/
theorem mxLoop_toBaseCom (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (v : String) (lo hi idxE : GExpr) (jf : Nat → Nat)
    (hidx : ∀ k, off + idxE.eval ((v, lo.eval env aenv + k) :: env) aenv = jf k) :
    (Circ.forRange v lo hi (mxCell idxE)).toBaseCom aenv dim env off
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun a k => Com.useq a (mxChan dim (jf k))) Com.cskip) := by
  refine FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl
    dim aenv env off v lo hi (mxCell idxE) (fun k => mxChan dim (jf k)) (fun k => ?_)
  have h := mxCell_toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off idxE
  rw [hidx k] at h
  exact h

/-- ★★★ …and every factor of that fold is a `measBitUncompute`, provided the loop stays on the
register.  This is the loop-level statement of §2. -/
theorem mxLoop_cells_are_measBitUncompute (dim : Nat) (jf : Nat → Nat)
    (hjf : ∀ k, jf k < dim) (k : Nat) :
    c_equiv (mxChan dim (jf k)) (measBitUncompute dim (jf k) (BaseUCom.ID (jf k))) :=
  mxChan_c_equiv_measBitUncompute dim (jf k) (hjf k)

/-! ## §4. THE SHIPPED `mxDescending`

The extracted gadget, with its own descending index expression, reached through §3. -/

/-- The frozen `mxDescending` body, quoted from the environment. -/
def mxDescendingBodyR : Circ :=
  Circ.forRange "k" (GExpr.lit 0) (GExpr.var "W")
    (mxCell (GExpr.add (GExpr.var "base")
      (GExpr.mul (GExpr.var "stride")
        (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k")))))

/-- ★ It IS the shipped body — not a transcription. -/
theorem mxDescendingBodyR_is_library :
    (FormalRV.Shor.Program.Gidney2025Direct.envD.find "mxDescending").map (·.body)
      = some mxDescendingBodyR := rfl

/-- **★★★★★ THE SHIPPED DESCENDING RELEASE LOOP, ON THE DENSITY RAIL.**  At any width and any
layout, `mxDescending` is the fold of per-bit measured releases at `base + stride*(W-1-k)` — the
descending order the paper's uncompute requires, read off the extracted AST. -/
theorem mxDescendingBodyR_toBaseCom (aenv : ArrEnv) (dim : Nat) (off W base stride : Nat) :
    mxDescendingBodyR.toBaseCom aenv dim
        [("W", W), ("base", base), ("stride", stride)] off
      = some ((List.range W).foldl
          (fun a k => Com.useq a (mxChan dim (off + (base + stride * (W - 1 - k))))) Com.cskip) := by
  have h := mxLoop_toBaseCom aenv dim [("W", W), ("base", base), ("stride", stride)] off
    "k" (GExpr.lit 0) (GExpr.var "W")
    (GExpr.add (GExpr.var "base")
      (GExpr.mul (GExpr.var "stride")
        (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k"))))
    (fun k => off + (base + stride * (W - 1 - k)))
    (fun k => by show off + (base + stride * (W - 1 - (0 + k))) = _; rw [Nat.zero_add])
  show (Circ.forRange "k" (GExpr.lit 0) (GExpr.var "W") _).toBaseCom _ _ _ _ = _
  rw [h]
  rfl

/-- ★★★ …hence `mxDescending` LOWERS at ∀ width — `Inline.lean` §54 proved this by the `lowerReady`
route; here it falls out of the channel itself, which is the stronger statement. -/
theorem mxDescendingBodyR_lowers (aenv : ArrEnv) (dim : Nat) (off W base stride : Nat) :
    (mxDescendingBodyR.toBaseCom aenv dim
      [("W", W), ("base", base), ("stride", stride)] off).isSome = true := by
  rw [mxDescendingBodyR_toBaseCom]; rfl

/-- **★★★★★ THE CONTENT, AT EVERY BIT.**  Provided the released band lies on the register, every
factor of `mxDescending`'s channel is the GE2021 coherence object `measBitUncompute`.

⇒ the last named gap on the density rail — the CONTENT of the measured releases — is closed for the
uncorrected family, at ∀ width, on the shipped AST. -/
theorem mxDescendingBodyR_cells (dim off W base stride : Nat)
    (hb : ∀ k, k < W → off + (base + stride * (W - 1 - k)) < dim) (k : Nat) (hk : k < W) :
    c_equiv (mxChan dim (off + (base + stride * (W - 1 - k))))
      (measBitUncompute dim (off + (base + stride * (W - 1 - k)))
        (BaseUCom.ID (off + (base + stride * (W - 1 - k))))) :=
  mxChan_c_equiv_measBitUncompute dim _ (hb k hk)

/-! ## §4b. ★★★★★★ THE WHOLE RELEASE LOOP'S CHANNEL, ON A GENERAL `ρ`

§2b gave one cell's channel; §4 gave the loop's `BaseCom` term as a `useq`-fold.  §4b joins them, and
the join is where the reuse discipline pays: the fold rule is **not** written here.  It is
`BaseComFold.c_eval_foldl_useq_cskip`, a statement about `BaseCom` and `c_eval` with no `Circ`, no
wires and no paper in it — so the GE2021 loop columns can consume the same lemma unchanged.

★ NOTE WHAT IS *NOT* NEEDED.  The numerical study (`validate_ff_release_channel.py` EXP 6) found the
loop's channel is also the PRODUCT Kraus family over `2^W` sign tuples — but that form needs the
released wires PAIRWISE DISTINCT, because its operators must commute.  The ITERATED form below needs
no such hypothesis: composition of channels is unconditional.  Preferring it is an abstraction
choice, and it is the cheaper obligation. -/

/-- **★★★★★ THE SHIPPED DESCENDING RELEASE LOOP AS AN ITERATED CHANNEL**, at ∀ width, ∀ layout, on an
    ARBITRARY `ρ`.  No wire conditions, no distinctness, no basis-state restriction. -/
theorem mxDescendingBodyR_channel (aenv : ArrEnv) (dim : Nat) (off W base stride : Nat)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    ∃ C, mxDescendingBodyR.toBaseCom aenv dim
          [("W", W), ("base", base), ("stride", stride)] off = some C
      ∧ c_eval C ρ = (List.range W).foldl
          (fun σ k => c_eval (mxChan dim (off + (base + stride * (W - 1 - k)))) σ) ρ := by
  refine ⟨_, mxDescendingBodyR_toBaseCom aenv dim off W base stride, ?_⟩
  exact FormalRV.Shor.ProgramAdapters.BaseComFold.c_eval_foldl_useq_cskip
    (fun k => mxChan dim (off + (base + stride * (W - 1 - k)))) (List.range W) ρ

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_channel

/-- **★★★★★★ …AND EVERY FACTOR IS THE EXPLICIT KRAUS PAIR.**  Composing §2b with the fold gives the
    frozen release loop as an iterated X-basis measure-and-reset, written out: at each `k` the state
    is sent to `K₋ σ K₋ᴴ + K₊ σ K₊ᴴ` at that bit's wire.

    ⇒ This is the first statement about a COMPOSITE Gidney-2025 object that holds on a general `ρ`.
    Every earlier composite result in this column is `pureOf → pureOf`, i.e. basis states only. -/
theorem mxDescendingBodyR_channel_kraus (aenv : ArrEnv) (dim : Nat) (off W base stride : Nat)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    ∃ C, mxDescendingBodyR.toBaseCom aenv dim
          [("W", W), ("base", base), ("stride", stride)] off = some C
      ∧ c_eval C ρ = (List.range W).foldl
          (fun σ k =>
            kMinus dim (off + (base + stride * (W - 1 - k))) * σ
                * (kMinus dim (off + (base + stride * (W - 1 - k)))).conjTranspose
              + kPlus dim (off + (base + stride * (W - 1 - k))) * σ
                * (kPlus dim (off + (base + stride * (W - 1 - k)))).conjTranspose) ρ := by
  obtain ⟨C, hC, hchan⟩ := mxDescendingBodyR_channel aenv dim off W base stride ρ
  refine ⟨C, hC, ?_⟩
  rw [hchan]
  -- the two folding functions are EQUAL, by `mxChan_kraus` at each cell
  have hf : (fun σ (k : Nat) => c_eval (mxChan dim (off + (base + stride * (W - 1 - k)))) σ)
      = (fun σ (k : Nat) =>
          kMinus dim (off + (base + stride * (W - 1 - k))) * σ
              * (kMinus dim (off + (base + stride * (W - 1 - k)))).conjTranspose
            + kPlus dim (off + (base + stride * (W - 1 - k))) * σ
              * (kPlus dim (off + (base + stride * (W - 1 - k)))).conjTranspose) := by
    funext σ k
    exact mxChan_kraus dim (off + (base + stride * (W - 1 - k))) σ
  rw [hf]

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_channel_kraus

/-! ## §4c. ★★★★★★ TRACE PRESERVATION — and the join to the Born layer

`mxChan_kraus` says WHAT the channel is; `mxChan_kraus_complete` says its Kraus operators are
complete.  §4c cashes that in: the release cell, and then the whole release loop, PRESERVE TRACE.

⇒ This is the first fact in the Gidney-2025 column that reaches the Born layer.  Total probability is
a trace, so `BandMarginal.partialMeasDensityAt_sum_eq_trace` — which until now had no consumer
anywhere — can finally be applied to a state the frozen program actually produces. -/

/-- **★★★★★ THE RELEASE CELL PRESERVES TRACE.**  `j < dim` enters through completeness only. -/
theorem mxChan_trace_preserving (dim j : Nat) (hj : j < dim)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    Matrix.trace (c_eval (mxChan dim j) ρ) = Matrix.trace ρ := by
  rw [mxChan_kraus dim j ρ]
  exact FormalRV.Shor.ProgramAdapters.BaseComFold.trace_kraus_two
    (kMinus dim j) (kPlus dim j) ρ (by rw [add_comm]; exact mxChan_kraus_complete dim j hj)

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxChan_trace_preserving

/-- **★★★★★★ …AND SO DOES THE WHOLE SHIPPED RELEASE LOOP**, at ∀ width and ∀ layout.

    ⚠ The band hypothesis is BOUNDED — `∀ k, k < W → …` — so it constrains only the `W` wires the
    loop actually releases.  An unbounded `∀ k` would be unsatisfiable once `stride > 0` pushes the
    index past `dim`, and the theorem would be vacuous while still passing the gate. -/
theorem mxDescendingBodyR_trace_preserving (aenv : ArrEnv) (dim : Nat) (off W base stride : Nat)
    (hb : ∀ k, k < W → off + (base + stride * (W - 1 - k)) < dim)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    ∃ C, mxDescendingBodyR.toBaseCom aenv dim
          [("W", W), ("base", base), ("stride", stride)] off = some C
      ∧ Matrix.trace (c_eval C ρ) = Matrix.trace ρ := by
  obtain ⟨C, hC, hchan⟩ := mxDescendingBodyR_channel aenv dim off W base stride ρ
  refine ⟨C, hC, ?_⟩
  rw [hchan]
  exact FormalRV.Shor.ProgramAdapters.BaseComFold.trace_preserved_foldl
    (fun k => mxChan dim (off + (base + stride * (W - 1 - k)))) (List.range W) ρ
    (fun k hk σ => mxChan_trace_preserving dim _ (hb k (List.mem_range.mp hk)) σ)

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_trace_preserving

/-- **★★★★★★ THE JOIN TO THE BORN LAYER.**  For ANY offset band `[lo, lo+w)` of the device, the
    band marginal of the state the shipped release loop outputs sums to `(trace ρ).re` — the input's
    total mass, unchanged.

    ⇒ `BandMarginal.partialMeasDensityAt_sum_eq_trace` finally has a consumer, and it is a state the
    FROZEN program produces rather than an arbitrary `ρ`.

    ⚠ SCOPE.  This is CONSERVATION of total mass, not NORMALIZATION: it says the outgoing marginal
    sums to whatever the incoming trace was.  Concluding `= 1` needs `trace ρ = 1` supplied by the
    caller, and concluding each term is `≥ 0` needs positivity of `ρ`, which this repo still does not
    state (`BandMarginal` §5's control). -/
theorem mxDescendingBodyR_band_marginal_total_mass (aenv : ArrEnv) (dim : Nat)
    (off W base stride lo w : Nat) (hfit : lo + w ≤ dim)
    (hb : ∀ k, k < W → off + (base + stride * (W - 1 - k)) < dim)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    ∃ C, mxDescendingBodyR.toBaseCom aenv dim
          [("W", W), ("base", base), ("stride", stride)] off = some C
      ∧ (∑ x : Fin (2 ^ w),
          FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt dim lo w hfit x
            (c_eval C ρ))
        = (Matrix.trace ρ).re := by
  obtain ⟨C, hC, htr⟩ := mxDescendingBodyR_trace_preserving aenv dim off W base stride hb ρ
  refine ⟨C, hC, ?_⟩
  rw [FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt_sum_eq_trace
      dim lo w hfit (c_eval C ρ), htr]

#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_band_marginal_total_mass

/-- ⚠★★★★★ **NON-VACUITY — the band bound and the fit bound are JOINTLY satisfiable**, at parameters
    where the loop genuinely releases more than one wire and the stride is the shipped `3`.

    At `dim = 8, W = 2, base = 0, stride = 3, off = 0` the released wires are `3` and `0`, both on
    the device; and a `4`-wide band at offset `0` fits.  So §4c's conclusion is not conditional on an
    empty hypothesis set — which for a bound of the form `wire k < dim` under a growing stride is the
    exact failure this repo has hit before. -/
theorem band_marginal_hypotheses_satisfiable :
    (∀ k, k < 2 → 0 + (0 + 3 * (2 - 1 - k)) < 8) ∧ 0 + 4 ≤ 8 := by
  refine ⟨fun k hk => by omega, by omega⟩

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.band_marginal_hypotheses_satisfiable

/-! ## §4d. ★★★★★★ POSITIVITY, AND THE SUB-DISTRIBUTION CAPSTONE

§4c gave conservation of total mass.  Its own scope note said the missing half was POSITIVITY, and
that this repo could not state it — `PosSemidef` had zero occurrences.  It can now
(`BandMarginal` §6), so §4d closes that half and assembles the interface.

⚠ Note positivity needs NO wire bound: it is per-Kraus-branch, so unlike trace preservation it does
not consume `j < dim`.  The two halves are genuinely independent. -/

open scoped ComplexOrder

/-- **★★★★★ THE RELEASE CELL PRESERVES POSITIVITY** — no wire bound needed. -/
theorem mxChan_psd_preserving (dim j : Nat)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (h : ρ.PosSemidef) :
    (c_eval (mxChan dim j) ρ).PosSemidef := by
  rw [mxChan_kraus dim j ρ]
  exact FormalRV.Shor.ProgramAdapters.BaseComFold.psd_kraus_two
    (kMinus dim j) (kPlus dim j) ρ h

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxChan_psd_preserving

/-- **★★★★★★ THE SHIPPED RELEASE LOOP'S OUTPUT BAND MARGINAL IS A SUB-NORMALISED BORN MARGINAL.**

    ⚠⚠ **DO NOT CALL THIS "A SUB-DISTRIBUTION"** — corrected after an adversarial audit.  The total
    mass is `(trace ρ).re`, which this module's own control shows can be `4`.  It becomes a
    sub-distribution only once the caller supplies `trace ρ ≤ 1`, and a probability distribution only
    at `trace ρ = 1`.  Note also that BOTH `hρ : ρ.PosSemidef` (provably load-bearing —
    `BandMarginal.positivity_hypothesis_is_load_bearing`) and the fit hypotheses `hb`/`hfit` are
    required; "∀ width and layout" means ∀ width and layout that FITS.

    For a positive-semidefinite input `ρ`, at ∀ width, ∀ layout, and for ANY offset band
    `[lo, lo+w)` of the device, the marginal `P` of the state the frozen `mxDescending` outputs
    satisfies all three of

        0 ≤ P x,      P x ≤ (trace ρ).re,      ∑ x, P x = (trace ρ).re.

    ⇒ At `trace ρ = 1` that is `0 ≤ P x ≤ 1` with `∑ P = 1`: **a probability distribution over the
    band's outcomes, produced by the frozen program.**  This is precisely the input interface the
    Ekerå–Håstad analyses consume (`EHResourceSeparatingMass.lean:300-312` asks for exactly
    `0 ≤ P x` and `∑ P ≤ 1`).

    ⚠ SCOPE.  It is the INTERFACE, not the analysis: nothing here says the mass sits on the GOOD
    outcome set, which is the per-outcome floor those routes additionally require and which is not
    proved for any G25 object. -/
theorem mxDescendingBodyR_band_marginal_subdistribution (aenv : ArrEnv) (dim : Nat)
    (off W base stride lo w : Nat) (hfit : lo + w ≤ dim)
    (hb : ∀ k, k < W → off + (base + stride * (W - 1 - k)) < dim)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (hpsd : ρ.PosSemidef) :
    ∃ C, mxDescendingBodyR.toBaseCom aenv dim
          [("W", W), ("base", base), ("stride", stride)] off = some C
      ∧ (∀ x : Fin (2 ^ w),
          0 ≤ FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt dim lo w hfit x
            (c_eval C ρ))
      ∧ (∀ x : Fin (2 ^ w),
          FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt dim lo w hfit x
            (c_eval C ρ) ≤ (Matrix.trace ρ).re)
      ∧ (∑ x : Fin (2 ^ w),
          FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt dim lo w hfit x
            (c_eval C ρ))
        = (Matrix.trace ρ).re := by
  obtain ⟨C, hC, hchan⟩ := mxDescendingBodyR_channel aenv dim off W base stride ρ
  -- the output is PSD …
  have hout : (c_eval C ρ).PosSemidef := by
    rw [hchan]
    exact FormalRV.Shor.ProgramAdapters.BaseComFold.psd_preserved_foldl
      (fun k => mxChan dim (off + (base + stride * (W - 1 - k)))) (List.range W) ρ hpsd
      (fun k _ σ hσ => mxChan_psd_preserving dim _ σ hσ)
  -- … and trace-preserving
  have htr : Matrix.trace (c_eval C ρ) = Matrix.trace ρ := by
    rw [hchan]
    exact FormalRV.Shor.ProgramAdapters.BaseComFold.trace_preserved_foldl
      (fun k => mxChan dim (off + (base + stride * (W - 1 - k)))) (List.range W) ρ
      (fun k hk σ => mxChan_trace_preserving dim _ (hb k (List.mem_range.mp hk)) σ)
  refine ⟨C, hC, fun x => ?_, fun x => ?_, ?_⟩
  · exact FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt_nonneg
      dim lo w hfit x (c_eval C ρ) hout
  · have := FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt_le_trace
      dim lo w hfit x (c_eval C ρ) hout
    rwa [htr] at this
  · rw [FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt_sum_eq_trace
      dim lo w hfit (c_eval C ρ), htr]

#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_band_marginal_subdistribution

/-! ## §4e. ★★★★★ THE SAME RESULT BY A SECOND, INDEPENDENT ROUTE — `ComOK`

§4c/§4d derive trace preservation and positivity from the cell's KRAUS DECOMPOSITION.  That route is
sharp but it is specific: it needed `mxChan_kraus`, which had to be proved.

`BaseComCPTP` gives a route that needs no decomposition at all: any `BaseCom` whose `embedU`s are
well-typed and whose `meas` wires are on the device is a channel, by structural induction.  §4e
checks the release column against it.

★ WHY BOTH ARE WORTH HAVING.  The Kraus route says WHICH channel; the `ComOK` route says THAT it is
one, and generalises to every gadget in the program — including the ones with no Kraus form proved.
Agreement of the two on the same object is also a real cross-check on both. -/

/-- The release cell is well-formed exactly when its wire is on the device. -/
theorem mxChan_comOK (dim j : Nat) (hj : j < dim) :
    FormalRV.Shor.ProgramAdapters.BaseComCPTP.ComOK (mxChan dim j) :=
  .useq (.embedU (BaseUCom.H_well_typed j hj))
    (.useq (.meas hj .cskip .cskip)
      (.meas hj (.embedU (BaseUCom.X_well_typed j hj)) .cskip))

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxChan_comOK

/-- **★★★★★ THE SHIPPED RELEASE LOOP IS A WELL-FORMED `BaseCom`** — hence a channel, by
    `BaseComCPTP.c_eval_trace_preserving` and `c_eval_psd_preserving`, with no appeal to any Kraus
    decomposition.  Premise bounded to the `W` wires the loop releases. -/
theorem mxDescendingBodyR_comOK (aenv : ArrEnv) (dim : Nat) (off W base stride : Nat)
    (hb : ∀ k, k < W → off + (base + stride * (W - 1 - k)) < dim) :
    ∃ C, mxDescendingBodyR.toBaseCom aenv dim
          [("W", W), ("base", base), ("stride", stride)] off = some C
      ∧ FormalRV.Shor.ProgramAdapters.BaseComCPTP.ComOK C := by
  refine ⟨_, mxDescendingBodyR_toBaseCom aenv dim off W base stride, ?_⟩
  exact FormalRV.Shor.ProgramAdapters.BaseComCPTP.comOK_foldl
    (fun k => mxChan dim (off + (base + stride * (W - 1 - k)))) (List.range W) Com.cskip .cskip
    (fun k hk => mxChan_comOK dim _ (hb k (List.mem_range.mp hk)))

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_comOK

/-- ★★★★ **THE TWO ROUTES AGREE.**  Trace preservation of the shipped release loop, obtained from
    `ComOK` alone — no Kraus form — matching `mxDescendingBodyR_trace_preserving` (§4c), which went
    through `mxChan_kraus`.  A genuine cross-check: the two proofs share no lemma below `c_eval`. -/
theorem mxDescendingBodyR_trace_preserving_via_comOK (aenv : ArrEnv) (dim : Nat)
    (off W base stride : Nat)
    (hb : ∀ k, k < W → off + (base + stride * (W - 1 - k)) < dim)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    ∃ C, mxDescendingBodyR.toBaseCom aenv dim
          [("W", W), ("base", base), ("stride", stride)] off = some C
      ∧ Matrix.trace (c_eval C ρ) = Matrix.trace ρ := by
  obtain ⟨C, hC, hok⟩ := mxDescendingBodyR_comOK aenv dim off W base stride hb
  exact ⟨C, hC, FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_trace_preserving hok ρ⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_trace_preserving_via_comOK

/-- ★★★★ **THE SHIPPED LOOP SATISFIES THE GENERAL WIRE CONDITIONS.**  `CircBaseComCPTP.wireOK` is the
    whole-language predicate; on the release loop every one of its conjuncts is the SAME band bound,
    because `mxCell q = H q ⨾ measure q q ⨾ cif q (X q)` touches only `q`.

    ⇒ this is what lets `toBaseCom_comOK` — the general 18-constructor bridge — be applied to a real
    frozen object, rather than remaining a theorem with no instance. -/
theorem mxDescendingBodyR_wireOK (dim : Nat) (aenv : ArrEnv) (off W base stride : Nat)
    (hb : ∀ k, k < W → off + (base + stride * (W - 1 - k)) < dim) :
    FormalRV.Shor.ProgramAdapters.CircBaseComCPTP.wireOK dim off mxDescendingBodyR
      [("W", W), ("base", base), ("stride", stride)] aenv := by
  intro k hk
  have hkW : k < W := by simpa using hk
  have hbound : off + (base + stride * (W - 1 - (0 + k))) < dim := by
    rw [Nat.zero_add]; exact hb k hkW
  exact ⟨hbound, hbound, hbound, hbound⟩

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_wireOK

/-- **★★★★★ THE FROZEN RELEASE LOOP'S IMAGE IS `ComOK` BY THE GENERAL BRIDGE** — a THIRD independent
    route to the same fact, now going through `CircBaseComCPTP.toBaseCom_comOK` rather than through
    either the Kraus decomposition (§4c) or the hand-built `comOK_foldl` (§4e).

    ⇒ `CircBaseComCPTP` is instantiated at a real frozen object; the general bridge is not a theorem
    without an instance. -/
theorem mxDescendingBodyR_comOK_via_bridge (dim : Nat) (aenv : ArrEnv) (off W base stride : Nat)
    (hlr : FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady mxDescendingBodyR = true)
    (hb : ∀ k, k < W → off + (base + stride * (W - 1 - k)) < dim) :
    ∃ C, mxDescendingBodyR.toBaseCom aenv dim
          [("W", W), ("base", base), ("stride", stride)] off = some C
      ∧ FormalRV.Shor.ProgramAdapters.BaseComCPTP.ComOK C := by
  refine ⟨_, mxDescendingBodyR_toBaseCom aenv dim off W base stride, ?_⟩
  exact FormalRV.Shor.ProgramAdapters.CircBaseComCPTP.toBaseCom_comOK dim aenv
    mxDescendingBodyR hlr _ off (mxDescendingBodyR_wireOK dim aenv off W base stride hb) _
    (mxDescendingBodyR_toBaseCom aenv dim off W base stride)

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_comOK_via_bridge

/-- ★ …and the `lowerReady` side condition it needs really does hold, by `rfl`. -/
theorem mxDescendingBodyR_lowerReady :
    FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady mxDescendingBodyR = true := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_lowerReady

/-! ## §5. NEGATIVE CONTROLS

★ The identification must not be an artefact of `measBitUncompute` being trivial or of `mxChan`
being `cskip`.  Both are refuted below. -/

/-- ⚠★★ The release channel is NOT the identity — it really measures. -/
theorem mxChan_ne_cskip (dim j : Nat) : mxChan dim j ≠ (Com.cskip : BaseCom dim) := by
  intro h; exact absurd h (by simp [mxChan])

/-- ⚠★★ …and it is not a straight-line unitary either: the `Com.meas` node is structurally there,
which is exactly why `Inline.lean` §56's `straightLine` refuses it. -/
theorem mxChan_is_not_embedU (dim j : Nat) (u : BaseUCom dim) :
    mxChan dim j ≠ Com.embedU u := by
  intro h; exact absurd h (by simp [mxChan])

/-! ## §6. ★★★★★ `gLoop1` — THE VARIABLE CAPTURE, FOUND, MEASURED AND FIXED

`Inline.lean` §7 recorded that `gLoop1` was the ONE gadget in the environment that `Circ.expand`
could not be trusted on: it binds `j` for its window index and passes `tOff + j*2^w1` into
`lookupPP`, whose body used to bind `j` as well.  Textual substitution then re-bound the caller's
index under the callee's loop.

★ That was diagnosed but never MEASURED.  Measuring it is what turned a proof-technique caveat into
a bug report.  At `W1=2, w1=1, D=2, expBase=0, dlogBase=10, addrBase=20, ppBase=30`, with every
`ite` resolving (so the emitted lists ARE the circuits), the two inliners disagreed in one wire:

    Circ.instantiate           … (30,10), (31,13), (20,31) …
    Circ.expand ∘ instantiate  … (30,10), (30,13), (20,31) …

i.e. window 0 read power-product wire 30 instead of 31 — `Tanf[jOut*2^w1 + S]` in place of
`Tanf[jOuter*2^w1 + S]`, **the wrong table row**.

⇒ Fixed at the source by α-renaming `lookupPP`'s inner binder `j → jOut`
(`Gidney2025Vocab.lean:36`).  `instantiate` substitutes literals so it never saw the difference; the
rename simply removes the collision `expand` was tripping on.  The two inliners now agree.

⚠ This is the one place in this arc where the extracted AST was edited.  It was edited because it
was wrong, which is the only licence the paper-faithfulness rule gives. -/

/-- The frozen `gLoop1` body, quoted from the environment. -/
def gLoop1Body : Circ :=
  ((FormalRV.Shor.Program.Gidney2025Direct.envD.filter (·.name == "gLoop1")).map (·.body)).headD
    Circ.skip

/-- The frozen `lookupPP` body, quoted from the environment. -/
def lookupPPBody : Circ :=
  ((FormalRV.Shor.Program.Gidney2025Direct.envD.filter (·.name == "lookupPP")).map (·.body)).headD
    Circ.skip

/-- ★★ `gLoop1` still binds `j` — the paper's window index is untouched. -/
theorem gLoop1_binders : FormalRV.Descent.CallInv.loopBinders gLoop1Body = ["j"] := rfl

/-- ★★ …and `lookupPP` no longer does.  This pair IS the fix. -/
theorem lookupPP_binders : FormalRV.Descent.CallInv.loopBinders lookupPPBody = ["S", "jOut"] := rfl

/-- ★★★ The collision is gone, stated as the disjointness `calleeSafe` actually checks. -/
theorem no_collision : (FormalRV.Descent.CallInv.loopBinders lookupPPBody).contains "j" = false :=
  rfl

/-- **★★★★★ `gLoop1` IS CAPTURE-SAFE.**  `Circ.expand` is licensed on it, so every `expand`-based
result in `Inline.lean` — the lowering of §54-§55, the collapse of §56, the join of §57 — now
applies to `gLoop1` as well, at ∀ width and with no `instantiate` detour. -/
theorem gLoop1_calleeSafe :
    FormalRV.Descent.CallInv.calleeSafe FormalRV.Shor.Program.Gidney2025Direct.envD gLoop1Body
      = true := rfl

set_option maxRecDepth 8000 in
/-- ★★★ …and the whole environment is now capture-safe, not just `gLoop1`.  ★ This is `rfl` on a
`Bool` computation over all 138 gadgets — kernel evaluation, not `decide` on a `Prop`. -/
theorem envD_calleeSafe :
    FormalRV.Shor.Program.Gidney2025Direct.envD.all
      (fun d => FormalRV.Descent.CallInv.calleeSafe
        FormalRV.Shor.Program.Gidney2025Direct.envD d.body) = true := rfl

/-- ⚠★★ NEGATIVE CONTROL: `calleeSafe` is not a predicate that accepts everything — the canonical
capture witness is still refused, so `envD_calleeSafe` is a real check. -/
theorem calleeSafe_refuses_capture :
    FormalRV.Descent.CallInv.calleeSafe
      [{ name := "g", params := ["x"],
         body := Circ.forRange "j" (GExpr.lit 0) (GExpr.lit 2) (Circ.X (GExpr.var "x")) }]
      (Circ.call "g" [GExpr.var "j"] MapExpr.idM) = false := rfl

/-- **★★★★ `gLoop1` LOWERS.**  Its `expand` is now the right circuit, and that circuit has a density
image — which is what `mxDescending` inside it needed §2 for. -/
theorem gLoop1_expand_lowers (dim off : Nat) (aenv : ArrEnv) (env : VarEnv) :
    ((Circ.expand FormalRV.Shor.Program.Gidney2025Direct.envD 7 gLoop1Body).toBaseCom
      aenv dim env off).isSome = true :=
  FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_lowers gLoop1Body 7 dim off aenv env rfl

/-! ## §7. THE CORRECTED RELEASE — `powerProductRelease` IS `measStep` VERBATIM

§2 handled the release with an EMPTY correction.  Gidney's power-product uncompute
(`GidneyPrograms.lean:439`) carries a real one — a `CZ` fixup paying the measurement's phase debt —
and its inner cell is

    H q ⨾ measure q q ⨾ cif q (CZ a b ⨾ X q)

which is `measStep q (Circ.CZ a b)` on the nose.  ★ So this needs NO new machinery at all: the
GE2021 theorem applies as stated, because `Circ.CZ a b = .ctrl a (.Rz b 0)` and `toBaseCom` has a
dedicated arm (`GateLangLower.lean:101`) sending exactly that shape to a SINGLE `Com.embedU`.  That
is the hypothesis `measStep_c_equiv_measBitUncompute` wants. -/

/-- The `CZ` correction's unitary, as `toBaseCom` builds it: the standard
`Rz · CNOT · Rz · CNOT · Rz` decomposition at `λ = -π`. -/
noncomputable def czU (dim ca ct : Nat) : BaseUCom dim :=
  UCom.seq (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat)) / 2) ca)
    (UCom.seq (BaseUCom.CNOT ca ct)
      (UCom.seq (BaseUCom.Rz (-(-(Real.pi / (2 : ℝ) ^ (0 : Nat)) / 2)) ct)
        (UCom.seq (BaseUCom.CNOT ca ct)
          (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat)) / 2) ct))))

/-- ★★ The `CZ` correction lowers to one `Com.embedU` — the hypothesis §7 turns on. -/
theorem CZ_toBaseCom (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (a b : GExpr) :
    (Circ.CZ a b).toBaseCom aenv dim env off
      = some (Com.embedU (czU dim (off + a.eval env aenv) (off + b.eval env aenv))) := rfl

/-- ★ The shipped cell IS `measStep` at the `CZ` correction — no adaptation. -/
theorem ppReleaseCell_is_measStep (q a b : GExpr) :
    Circ.seq (Circ.H q) (Circ.seq (Circ.measure q q)
        (Circ.cif q (Circ.seq (Circ.CZ a b) (Circ.X q))))
      = measStep q (Circ.CZ a b) := rfl

/-- **★★★★★ THE CORRECTED RELEASE IS `measBitUncompute` TOO**, with the `CZ` fixup as its
correction — so the whole measured-release family of the frozen program, corrected and
uncorrected alike, is now the object the GE2021 coherence theorems are stated about. -/
theorem ppReleaseCell_c_equiv_measBitUncompute (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (off : Nat) (q a b : GExpr) :
    ∃ C, (measStep q (Circ.CZ a b)).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (measBitUncompute dim (off + q.eval env aenv)
          (czU dim (off + a.eval env aenv) (off + b.eval env aenv))) :=
  measStep_c_equiv_measBitUncompute aenv dim env off q (Circ.CZ a b) _
    (CZ_toBaseCom aenv dim env off a b)

/-! ## §8. `gidneyModAddBack` — the keystone's flag release

The keystone's second half (`Gidney2025Vocab.lean:200`) ends by releasing its fixup flag in the X
basis, and it does so with the SAME uncorrected cell `mxDescending` uses.  ★ One `rfl` and §2
carries it — which is the point of having factored the cell out rather than proving `mxDescending`
in isolation. -/

/-- The frozen `gidneyModAddBack` body, quoted from the environment. -/
def gidneyModAddBackBody : Circ :=
  ((FormalRV.Shor.Program.Gidney2025Direct.envD.filter (·.name == "gidneyModAddBack")).map
    (·.body)).headD Circ.skip

/-- The wire the flag lives on: `3(bits+1)+2` in Gidney's stride-3 layout. -/
def flagWire : GExpr :=
  GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var "bits") (GExpr.lit 1))) (GExpr.lit 2)

/-- **★★★ THE KEYSTONE'S TAIL IS THE RELEASE CELL.**  Quoted from the environment, so this is the
shipped body and not a transcription. -/
theorem gidneyModAddBackBody_tail :
    gidneyModAddBackBody
      = Circ.seq
          (Circ.CX (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "bits")) (GExpr.lit 1)) flagWire)
          (Circ.seq
            (Circ.call "conditionalAddPNC"
              [GExpr.add (GExpr.var "bits") (GExpr.lit 1), flagWire,
               GExpr.var "p", GExpr.var "cb"] MapExpr.idM)
            (mxCell flagWire)) := rfl

/-- **★★★★ …so the keystone's flag release has the same channel**, at ∀ width and ∀ offset.  The
fixup ancilla that makes the modular adder reusable is released by exactly the GE2021 coherence
object. -/
theorem gidneyModAddBack_release_c_equiv (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (hj : off + flagWire.eval env aenv < dim) :
    ∃ C, (mxCell flagWire).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (measBitUncompute dim (off + flagWire.eval env aenv)
          (BaseUCom.ID (off + flagWire.eval env aenv))) :=
  mxCell_c_equiv_measBitUncompute aenv dim env off flagWire hj

/-! ## §9. ★★★★★ THE BRIDGE'S RELEASE THEOREMS, ANCHORED TO THE LIBRARY

`CircMeasuredRailBridge` §11 proves `mxDescending`'s channel clears its band — but states it about
`mxDescBody`, a hand-transcribed `def` in that file, and its own ⚠ note says so: the anchor names a
DIFFERENT constant and "`mxDescBody = … := rfl` would close it in one line, but that line does not
exist, and until it does §11 is about a transcription."

★ §9 is that line.  `mxDescendingBodyR` IS the frozen body (`mxDescendingBodyR_is_library`, §4,
anchors it to `envD.find "mxDescending"` by `rfl`), and the bridge's transcription is the same term,
so every release theorem the bridge proves becomes a theorem about the SHIPPED gadget. -/

/-- ★★★ The bridge's transcription and the library-anchored body are the same `Circ`. -/
theorem mxDescBody_is_mxDescendingBodyR :
    FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxDescBody = mxDescendingBodyR := rfl

/-- **★★★★★ THE SHIPPED `mxDescending` CLEARS ITS BAND, ON THE DENSITY RAIL.**  No longer a
statement about a transcription: `mxDescendingBodyR_is_library` puts this on the frozen program.

⇒ The X-basis release — the construct that makes `gLoop3Step`, `gLoop4Step` and `gUnloop3Step`
unreachable by `Circ.denote` — is fully characterised on the shipped AST at ∀ width and ∀ layout. -/
theorem mxDescendingBodyR_channel_clears (dim off W base stride : Nat)
    (hb : ∀ k, off + (base + stride * (W - 1 - k)) < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      mxDescendingBodyR.toBaseCom [] dim [("W", W), ("base", base), ("stride", stride)] off = some C
        ∧ c_eval C (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)
          = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
              ((List.range W).foldl
                (fun g k => update g (off + (base + stride * (W - 1 - k))) false) f) := by
  rw [← mxDescBody_is_mxDescendingBodyR]
  exact FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxDescBody_channel_clears
    dim off W base stride hb f

/-- **★★★★★ …AND AT ANY CALLER'S EXPRESSIONS.**  The generic form, also on the library object.
`gLoop3Step` reaches `mxDescending` as `[add (v "ell") n1, v "helpBase", n3]`; this is that
instance's channel. -/
theorem mxDescendingG_channel_clears_library (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (WE baseE strideE : GExpr) (W base stride : Nat)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = W)
    (hbk : ∀ k, baseE.eval (("k", k) :: env) aenv = base)
    (hsk : ∀ k, strideE.eval (("k", k) :: env) aenv = stride)
    (hWe : WE.eval env aenv = W)
    (hband : ∀ k, k < W → off + (base + stride * (W - 1 - k)) < dim)
    (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      (Circ.forRange "k" (GExpr.lit 0) WE
          (mxCell (GExpr.add baseE (GExpr.mul strideE
            (GExpr.sub (GExpr.sub WE (GExpr.lit 1)) (GExpr.var "k")))))).toBaseCom
          aenv dim env off = some C
        ∧ c_eval C (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)
          = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
              ((List.range W).foldl
                (fun g k => update g (off + (base + stride * (W - 1 - k))) false) f) :=
  FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxDescendingG_channel_clears
    dim aenv env off WE baseE strideE W base stride hWk hbk hsk hWe hband f

/-- ★★★ THE SAME LINE FOR THE Z-BASIS TWIN.  `CircMeasuredRailBridge` §6 carries the identical ⚠ —
its `mzDescBody` is a transcription and the anchor names `Inline.mzDescendingBody`, a different
constant, with no theorem identifying them.  They are the same term. -/
theorem mzDescBody_is_library_body :
    FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzDescBody
      = FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzDescendingBody := rfl

/-- **★★★★★ THE SHIPPED `mzDescending` CLEARS ITS BAND** — on the library object, via §6. -/
theorem mzDescendingBody_channel_clears (dim off W base stride : Nat)
    (hb : ∀ k, off + (base + stride * (W - 1 - k)) < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      (FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzDescendingBody).toBaseCom [] dim
          [("W", W), ("base", base), ("stride", stride)] off = some C
        ∧ c_eval C (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)
          = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
              ((List.range W).foldl
                (fun g k => update g (off + (base + stride * (W - 1 - k))) false) f) := by
  rw [← mzDescBody_is_library_body]
  exact FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzDescBody_channel_clears
    dim off W base stride hb f

/-! ## §10. ★★★★★ LIMB 5 OF `gLoop3Step`, AT THE ARGUMENTS THE PROGRAM ACTUALLY PASSES

§9 gives `mxDescending`'s channel at ANY caller's expressions.  `gLoop3Step` calls it as

    gc "mxDescending" [add (v "ell") n1, v "helpBase", n3]

(`Gidney2025Direct.lean:891-911`, limb 5), so §10 is that instance — a concrete limb of a concrete
L5 step gadget, on the density rail, at the shipped arguments.

★ Note what carries the weight: the release is `H ; mz`, so `Circ.denote` sends it to the IDENTITY
and any denote-level theorem about this limb would be false.  The statement is only available
because the density rail sees the `H`. -/

/-- **★★★★★ `gLoop3Step`'s RELEASE LIMB, CHARACTERISED.**  The helper register's top `ell+1` cells
are cleared, descending, at stride 3 — at ∀ `ell`, ∀ `helpBase`, ∀ offset, ∀ register size that fits
the band. -/
theorem gLoop3Step_limb5_release (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (ell helpBase : Nat)
    (hellk : ∀ k, (GExpr.var "ell").eval (("k", k) :: env) aenv = ell)
    (hhelpk : ∀ k, (GExpr.var "helpBase").eval (("k", k) :: env) aenv = helpBase)
    (helle : (GExpr.var "ell").eval env aenv = ell)
    (hband : ∀ k, k < ell + 1 → off + (helpBase + 3 * (ell + 1 - 1 - k)) < dim)
    (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      (Circ.forRange "k" (GExpr.lit 0) (GExpr.add (GExpr.var "ell") (GExpr.lit 1))
          (mxCell (GExpr.add (GExpr.var "helpBase") (GExpr.mul (GExpr.lit 3)
            (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "ell") (GExpr.lit 1)) (GExpr.lit 1))
              (GExpr.var "k")))))).toBaseCom aenv dim env off = some C
        ∧ c_eval C (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)
          = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
              ((List.range (ell + 1)).foldl
                (fun g k => update g (off + (helpBase + 3 * (ell + 1 - 1 - k))) false) f) :=
  mxDescendingG_channel_clears_library dim aenv env off
    (GExpr.add (GExpr.var "ell") (GExpr.lit 1)) (GExpr.var "helpBase") (GExpr.lit 3)
    (ell + 1) helpBase 3
    (fun k => by show (GExpr.var "ell").eval (("k", k) :: env) aenv + 1 = ell + 1; rw [hellk k])
    hhelpk (fun _ => rfl)
    (by show (GExpr.var "ell").eval env aenv + 1 = ell + 1; rw [helle])
    hband f

/-- ⚠★★★ NOT VACUOUS at a concrete shipped layout: `ell = 4` (five helper cells), helper register
based at wire 32 with the program's stride 3, offset 0, inside 128 qubits. -/
theorem gLoop3Step_limb5_band_inhabited :
    ∀ k, k < 4 + 1 → 0 + (32 + 3 * (4 + 1 - 1 - k)) < 128 := by
  intro k _; omega

/-- ⚠★★★ …and the band condition is a REAL constraint — the same helper register does not fit a
45-qubit device, because the loop's first release sits at `32 + 3*4 = 44`… which does fit, while
`ell = 6` at the same base does not. -/
theorem gLoop3Step_limb5_band_refuses :
    ¬ (∀ k, k < 6 + 1 → 0 + (32 + 3 * (6 + 1 - 1 - k)) < 45) := by
  intro h
  have := h 0 (by omega)
  omega

/-! ## §11. ★★★★★ THE MEASURED RAIL REACHES THE DENSITY RAIL — correcting a wrong "absent"

I reported that no `EGate.applyNat` ↔ `c_eval` bridge existed and that L5 limbs 4/6 were therefore
blocked on building one.  **That was wrong.**  `EGateToUnitaryBridge.eGate_toCom_basis` (`:180`) is
exactly that bridge, and its conclusion is already in `pureOf` shape.

⚠ Its documented scope is BASIS STATES only — `EGate.toCom` realises `EGate.mz` as a Z-basis
`measReset`, which decoheres a superposed address (`MeasuredLookupAddUnary.lean:52-58`).  That
caveat does not bite here: every statement in this density column is a `pureOf → pureOf` statement,
which is precisely the basis-state regime. -/

/-- **★★★★★ A MEASURED `EGate`'s CHANNEL IS ITS BOOLEAN SEMANTICS, ON BASIS STATES.**  The `pureOf`
form of `eGate_toCom_basis` — the shape every theorem in this column consumes. -/
theorem egate_channel_pureOf (dim : Nat) (g : FormalRV.Shor.MeasUncompute.EGate)
    (hwt : FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt dim g) (f : Nat → Bool) :
    c_eval (FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom dim g)
        (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)
      = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
          (FormalRV.Shor.MeasUncompute.EGate.applyNat g f) :=
  FormalRV.Shor.EGateToUnitaryBridge.eGate_toCom_basis dim g hwt f

/-! ## §12. ★★★★★ THE NAIVE DENSITY/EGate AGREEMENT IS FALSE — MACHINE-CHECKED

I named `toBaseCom_eq_toEGate_of_mzFragment` as the last gap blocking L5 limbs 4/6 (the embedded
measured modular adders), by analogy with the DENOTE-rail lemma `denote_eq_toEGate_of_mzFragment`,
which exists and is true.

⚠ **The density analogue is FALSE as a term equality**, and §12 proves it rather than asserting it.
`Circ.mz` is a DEF (`GateLang.lean:209`), `.seq (.measure q q) (.cif q (.X q))`, and `toBaseCom` has
no peephole for it — so it emits a `Com.useq` of TWO measurements. `EGate.toCom` emits ONE
(`measReset`). Different constructors of `Com`, so nothing definitional can bridge them.

⇒ The correct statement is up to `BaseCom.c_equiv`, not `=`, and it needs a STRICTLY STRONGER guard
than `mzFragment`: `toEGate` sends `.Rz _ _` to `.base .I` while `toBaseCom` emits a genuine
rotation, so the two rails disagree outright on any circuit containing `Rz`. An `rzFree` conjunct is
mandatory. See the memory note `mz-fragment-density-rail-is-not-term-equality`.

★ Recorded as a theorem because a refuted plan that lives only in prose gets re-attempted. -/

/-- **★★★★★ THE TWO RAILS DO NOT AGREE ON THE NOSE.**  `Circ.mz`'s density lowering carries an extra
leading bare measurement that `EGate.toCom` does not emit.

⇒ Any future attempt at `c.toBaseCom … = some (EGate.toCom dim (toEGate … c))` is refuted at
`c := Circ.mz q`; the agreement must be stated up to `c_equiv`. -/
theorem mzChan_ne_egate_toCom_mz (dim j : Nat) :
    FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzChan dim j
      ≠ FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom dim
          (FormalRV.Shor.MeasUncompute.EGate.mz j) := by
  intro h
  simp only [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzChan,
    FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom,
    FormalRV.Shor.EGateToUnitaryBridge.measReset] at h
  cases h

end FormalRV.Shor.ProgramAdapters.Gidney2025.Release

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.cskip_c_equiv_embedU_ID
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescending_cell_is_mxCell
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxCell_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxCell_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxChan_c_equiv_measStep_skip
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxChan_c_equiv_measBitUncompute
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxCell_c_equiv_measBitUncompute
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxLoop_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxLoop_cells_are_measBitUncompute
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_cells
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxChan_ne_cskip
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxChan_is_not_embedU
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.gLoop1_binders
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.lookupPP_binders
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.no_collision
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.gLoop1_calleeSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.envD_calleeSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.calleeSafe_refuses_capture
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.gLoop1_expand_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.CZ_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.ppReleaseCell_is_measStep
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.ppReleaseCell_c_equiv_measBitUncompute
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.gidneyModAddBackBody_tail
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.gidneyModAddBack_release_c_equiv
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescBody_is_mxDescendingBodyR
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingBodyR_channel_clears
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mxDescendingG_channel_clears_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mzDescBody_is_library_body
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mzDescendingBody_channel_clears
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.gLoop3Step_limb5_release
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.gLoop3Step_limb5_band_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.gLoop3Step_limb5_band_refuses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.egate_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Release.mzChan_ne_egate_toCom_mz
