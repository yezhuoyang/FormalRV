/-
  Exercise.Spec.MeasAdderAncilla — ★★★★★★ **`measAdder_A2` IS DISCHARGED, AND WITH IT
  `measAdder_A`.  `measAdderSpecProved : GadgetSpec` IS AN INHABITED RECORD — MeasAdder is 10/10.**

  `A1` (`MeasAdderClassical`) was the per-branch half.  `A2` is the OUTCOME-AVERAGED half — the
  channel clause, `∀ ρ : DensityMat dim`, with NO precondition on `ρ` at all:

    `∀ i < n,  proj (carry_idx i) dim true * c_eval C ρ * (proj (carry_idx i) dim true)ᴴ = 0`

  and it does NOT follow from `A1` (basis inputs only) nor from `vAll_clears_carries` (the value
  column).  It is proved here in two independent halves.

  ★★ HALF ONE — THE RELEASE CELL *CREATES* THE ZERO (§0–§3).  ⚠⚠ **RE-DERIVED 2026-08-18 ON THE
  RECORDED CELL, AND `∀ ρ` BECAME `∀ RECORD-CLEAN ρ`.**  The paragraph below describes the ALIASED
  cell `mxRzCell` (`measure c c`), which is what the program emitted while the lowering discarded
  `Circ.measure`'s record index.  The shipped cell is `mxIntoCell` (`measure c s`), its reset is
  conditioned on the SLOT, and `zeroAt_release_into` is the replacement — same skeleton, one
  hypothesis, and a genuinely different selection argument.  `zeroAt_meas_fix_X` is KEPT: it is
  still the aliased cell's rule and it is still `∀ ρ`.

  The X-basis release WAS `mxRzCell c P = H c ⨾ (measure c c ⨾ cif c (P ⨾ X c))`, so its lowering
  ends in `Com.meas q (Pc ⨾ X q) cskip`, whose channel is
  `X_q · c_eval Pc (P₁ σ P₁ᴴ) · X_qᴴ  +  P₀ σ P₀ᴴ`.
   * the `cskip` branch dies on `P₀ · P₀ = P₀` (idempotence);
   * the fixup branch dies on `P₀ · X_q = X_q · P₁` (`σx_mul_proj1` lifted through `pad_u`) —
     PROVIDED `Pc` maps the `|1⟩` eigenspace of `q` into itself.
  That proviso is the ONLY place the fixup's identity matters, and `maFix r t = X t ⨾ ctrl r (Rz t 0)
  ⨾ X t` touches wires `3i` and `3i+1` only, never `q = 3i+2` — so it is `is_fresh` at `q` and
  `pad_u_comm_uc_eval_of_fresh` (the SHIPPED commutation) discharges it.  ⚠ `Grover.ZeroAt`'s
  nine-lemma calculus is all at `proj … false`; §0 adds the four-line `|1⟩` mirror (`OneAt`) that
  the release branch needs.  No `FormalRV/` file is edited.

  ★★ HALF TWO — THE TAIL *PRESERVES* IT (§2, §4–§7).
  A second ledger over the SAME `unrollAsc` peeling `MeasAdderState` §S1–§S5 built for `StL`, but
  carrying `GroverAncilla`'s `PZ`/`KZ` (preserves `ZeroAt` at wire `q`) instead of a bit function.
  ⚠ THAT CALCULUS IS REUSED, NOT RE-DERIVED — `PZ`, `KZ`, `kz_seq`, `kz_unrollAsc`, `kz_CX`,
  `lower_seq_inv` and the four `pz_*` leaves are `Exercise.Spec.GroverAncilla`'s, imported.  The
  only new predicate is `CZc` ("clears `q` from EVERY input"), with three composition rules:
  `CZc b → CZc (a ⨾ b)`, `CZc a → KZ b → CZc (a ⨾ b)`, and `cz_unrollAsc` (one distinguished trip
  clears, every LATER trip preserves).
  ★ Importing Grover's column costs nothing: `Exercise.Spec.MeasAdderResource` already imports
  `Exercise.Spec.Grover`, so `Grover.olean` was in MeasAdder's closure before this file existed.

  ★★ WHY THE TAIL IS OFF-WIRE, CONCRETELY.  All three reverse gadgets END with their own release:
  `gidneyMeasLastRev i`, `gidneyMeasInteriorRev i` and `gidneyMeasFirstRev` (carry `0`).  After the
  release of carry `i` the remaining program touches only wires `< 3i+2`:
   * `gidneyMeasInteriorRev m` touches `{3(m−1)+2, 3m, 3m+1, 3m+2, 3m+3, 3m+4}`, i.e. `≤ 3m+4`, and
     the loop runs `m` DOWNWARD, so every later trip has `3m+4 ≤ 3(i−1)+4 = 3i+1 < 3i+2`;
   * `gidneyMeasFirstRev` touches `{0,1,2,3,4}`, and `3i+2 ≥ 5` for every `i ≥ 1`.
  ⇒ one uniform side condition per gadget (`3m+4 < q`, `4 < q`), discharged by `omega`.

  ⚠ HONEST LIMITS.
   * `A2` is guarded by `∀ C, lowerProg … = some C → …`.  §9 CONTROL 1 shows that lowering EXISTS
     at every `W`-admitted point (via `measAdder_lowers_holds`; it used to reuse
     `StL_measAdderProg`, which `MeasAdderState` deleted when it refuted the pure-state ledger for
     the release), so the implication is never discharged against `none`.  Without that control the
     clause would be refusal-satisfiable.
   * ⚠⚠ **`A2` NOW CARRIES A RECORD-CLEANLINESS PRECONDITION, AND WITHOUT IT IT IS FALSE** — see
     §8's box.  It is still a CHANNEL claim (`ρ` arbitrary otherwise), and §9 CONTROL 2 shows the
     precondition is satisfied by the canonical input at every `W`-admitted point.
   * `A2` needs NO `dim` bound — none of its steps do.  `W`'s `3n ≤ dim` is what makes
     `carry_idx i < dim`, i.e. what makes the projector a REAL projector rather than a padded
     degenerate one; that is a strength remark about `W`, not a hypothesis of this proof.
   * `A2` is true at channel strength while `S` at the same strength is FALSE
     (`measAdder_N_false_at`).  That asymmetry is `SPEC_NORM.md` §3's whole point and is unchanged.
   * ⚠ This file proves the LEAN `Prop` `measAdder_A`.  The prose "the ancillas are clean" is the
     same statement here (unlike Grover's `A`, whose prose is strictly stronger than its `Prop`).
-/
import Exercise.Spec.MeasAdderClassical
import Exercise.Spec.GroverAncilla
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000

-- ⚠ A `theorem SENTINEL : (1:Nat) = 2 := rfl` sat here for every verification run of this file and
-- ERRORED every time; it is removed only so the shipped file is EXIT=0.

namespace Exercise.Spec.MeasAdderAncilla

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.Program.GateLang
open FormalRV.Lang (elabAt)
open FormalRV.Shor.ProgramAdapters.CircMzFragment (mxRzCell)
open Exercise.Spec.Grover (ZeroAt zeroAt_add zeroAt_embedU_fresh)
open Exercise.Spec.GroverAncilla (PZ KZ pz_cskip pz_useq pz_embedU pz_meas
  lower_seq_inv lower_cif_inv kz_skip kz_seq kz_unrollAsc kz_X kz_H kz_CX kz_measure kz_cif)
open Exercise.Spec.MeasAdder (genv maFix maFix_toBaseCom release_elab_eq mxIntoCell
  mxIntoCell_toBaseCom)
open Matrix

/-! ## §0. THE `|1⟩` SIDE OF THE PROJECTOR CALCULUS -/

theorem uc_eval_X' (dim n : Nat) :
    uc_eval (BaseUCom.X n : BaseUCom dim) = pad_u dim n σx := by
  show pad_u dim n (rotation Real.pi 0 Real.pi) = pad_u dim n σx
  rw [rotation_X]

/-- Wire `q` is `|1⟩` in `ρ`.  The mirror of `Grover.ZeroAt`. -/
def OneAt (dim q : Nat) (ρ : DensityMat dim) : Prop := proj q dim true * ρ = ρ

theorem oneAt_embedU_fresh (dim q : Nat) (u : BaseUCom dim) (hfr : BaseUCom.is_fresh q u)
    (ρ : DensityMat dim) (h : OneAt dim q ρ) : OneAt dim q (c_eval (Com.embedU u) ρ) := by
  show proj q dim true * (uc_eval u * ρ * (uc_eval u)ᴴ) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    show proj q dim true * uc_eval u = uc_eval u * proj q dim true from
      FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh q u hfr _,
    Matrix.mul_assoc (uc_eval u) (proj q dim true) ρ, h]
  rfl

/-! ### §0a. ★★ THE PROJECTOR ALGEBRA THE **RECORDED** RELEASE NEEDS

⚠ These five are new on 2026-08-18 and they exist because the release cell now measures ONE wire
(`qc`) and conditions on ANOTHER (the record slot `sl`).  Every statement is ONE-SIDED
(`proj q v * ρ = ρ`), which is what `ZeroAt` / `OneAt` are, so nothing here needs `ρ` positive. -/

/-- "wire `q` reads `v`" is transported by conjugation with anything that commutes with the
    reading projector. -/
theorem projAt_conj_comm (dim q : Nat) (v : Bool) (U : Square dim)
    (hc : proj q dim v * U = U * proj q dim v) (ρ : DensityMat dim)
    (h : proj q dim v * ρ = ρ) : proj q dim v * (U * ρ * Uᴴ) = U * ρ * Uᴴ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc U (proj q dim v) ρ, h]

/-- …in particular by a projector at a DIFFERENT wire. -/
theorem projAt_conj_proj (dim q r : Nat) (v b : Bool) (hqr : q ≠ r) (ρ : DensityMat dim)
    (h : proj q dim v * ρ = ρ) :
    proj q dim v * (proj r dim b * ρ * (proj r dim b)ᴴ) = proj r dim b * ρ * (proj r dim b)ᴴ :=
  projAt_conj_comm dim q v (proj r dim b) (pad_u_disjoint_comm' dim q r _ _ hqr) ρ h

/-- Conjugating by a wire's OWN projector makes that wire read that value. -/
theorem projAt_self (dim q : Nat) (v : Bool) (ρ : DensityMat dim) :
    proj q dim v * (proj q dim v * ρ * (proj q dim v)ᴴ) = proj q dim v * ρ * (proj q dim v)ᴴ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj]

/-- …and by the OPPOSITE projector kills it. -/
theorem projAt_kill (dim q : Nat) (v b : Bool) (hb : b ≠ v) (ρ : DensityMat dim)
    (h : proj q dim v * ρ = ρ) : proj q dim b * ρ * (proj q dim b)ᴴ = 0 := by
  conv_lhs => rw [← h]
  rw [← Matrix.mul_assoc, BaseUCom.proj_mul_proj_ne q dim b v hb, Matrix.zero_mul,
    Matrix.zero_mul]

/-- `X` swaps the two readings — both directions at once. -/
theorem proj_X_swap (dim q : Nat) (v : Bool) :
    proj q dim v * uc_eval (BaseUCom.X q : BaseUCom dim)
      = uc_eval (BaseUCom.X q : BaseUCom dim) * proj q dim (!v) := by
  rw [uc_eval_X']
  show pad_u dim q (BaseUCom.bool_to_matrix v) * pad_u dim q σx
      = pad_u dim q σx * pad_u dim q (BaseUCom.bool_to_matrix (!v))
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
  congr 1
  cases v
  · exact σx_mul_proj1.symm
  · exact σx_mul_proj0.symm

/-- ★ The two instances, with `!v` already reduced — `rw` will not see through `!true`. -/
theorem proj_true_X (dim q : Nat) :
    proj q dim true * uc_eval (BaseUCom.X q : BaseUCom dim)
      = uc_eval (BaseUCom.X q : BaseUCom dim) * proj q dim false := proj_X_swap dim q true

theorem proj_false_X (dim q : Nat) :
    proj q dim false * uc_eval (BaseUCom.X q : BaseUCom dim)
      = uc_eval (BaseUCom.X q : BaseUCom dim) * proj q dim true := proj_X_swap dim q false

/-- ★★★ **THE RELEASE CELL'S LAST OP ANNIHILATES THE `|1⟩` PROJECTOR, FOR EVERY INPUT STATE.**
No hypothesis on `ρ` — that is the whole point of `A2`.  `P₁·P₀ = 0` kills the `cskip` branch and
`P₀·X = X·P₁` kills the fixup branch, once the fixup is known to preserve `OneAt`. -/
theorem zeroAt_meas_fix_X (dim q : Nat) (Pc : BaseCom dim)
    (hP : ∀ σ : DensityMat dim, OneAt dim q σ → OneAt dim q (c_eval Pc σ))
    (ρ : DensityMat dim) :
    ZeroAt dim q
      (c_eval (Com.meas q (Com.useq Pc (Com.embedU (BaseUCom.X q))) Com.cskip) ρ) := by
  have hPX : proj q dim false * uc_eval (BaseUCom.X q : BaseUCom dim)
      = uc_eval (BaseUCom.X q : BaseUCom dim) * proj q dim true := by
    rw [uc_eval_X']
    show pad_u dim q proj0 * pad_u dim q σx = pad_u dim q σx * pad_u dim q proj1
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, σx_mul_proj1]
  have hbr : OneAt dim q (proj q dim true * ρ * (proj q dim true)ᴴ) := by
    show proj q dim true * (proj q dim true * ρ * (proj q dim true)ᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj]
  have hM : proj q dim true * c_eval Pc (proj q dim true * ρ * (proj q dim true)ᴴ)
      = c_eval Pc (proj q dim true * ρ * (proj q dim true)ᴴ) := hP _ hbr
  show proj q dim false * (c_eval (Com.useq Pc (Com.embedU (BaseUCom.X q)))
        (proj q dim true * ρ * (proj q dim true)ᴴ)
      + c_eval Com.cskip (proj q dim false * ρ * (proj q dim false)ᴴ)) = _
  rw [Matrix.mul_add]
  congr 1
  · show proj q dim false * (uc_eval (BaseUCom.X q : BaseUCom dim)
        * c_eval Pc (proj q dim true * ρ * (proj q dim true)ᴴ)
        * (uc_eval (BaseUCom.X q : BaseUCom dim))ᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPX,
      Matrix.mul_assoc (uc_eval (BaseUCom.X q : BaseUCom dim)) (proj q dim true)
        (c_eval Pc (proj q dim true * ρ * (proj q dim true)ᴴ)), hM]
    rfl
  · show proj q dim false * (proj q dim false * ρ * (proj q dim false)ᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj]
    rfl

/-- ★ `ZeroAt` IS `A2`'s CLAUSE.  `P₁·P₀ = 0`. -/
theorem a2_of_zeroAt (dim q : Nat) (σ : DensityMat dim) (h : ZeroAt dim q σ) :
    proj q dim true * σ * (proj q dim true)ᴴ = 0 := by
  have h0 : proj q dim true * σ = 0 := by
    conv_lhs => rw [← h]
    rw [← Matrix.mul_assoc, BaseUCom.proj_mul_proj_ne q dim true false (by simp),
      Matrix.zero_mul]
  rw [h0, Matrix.zero_mul]

/-- ★★★★★★ **THE RECORDED RELEASE CLEARS ITS CARRY — GIVEN A CLEAN RECORD SLOT.**

⚠⚠ **`zeroAt_meas_fix_X` ALONE NO LONGER REACHES THE SHIPPED CELL, AND `∀ ρ` IS NOW FALSE.**  The
cell used to alias its record to the carry (`measure c c`), so the reset was conditioned on the
very wire it reset and no hypothesis on `ρ` was needed.  The lowering honours the record index now
(`measure c s`), and the reset fires on the RECORD reading — so on an input whose slot already
holds `1` the two branches SWAP: the write XORs back to `0`, the guard selects the wrong branch,
and the carry ends at `|1⟩` in ALL of the weight.  ⇒ the honest statement carries `ZeroAt dim sl ρ`,
which is the density-level form of the language's own "RECORDS DEFAULT TO 0" rule.

**THE ARGUMENT, IN FOUR LINES.**  After `H qc` the slot is still clean.  The carry measurement
splits the state into `A` (carry `1`, and `X sl` has just made the slot `1`) and `B` (carry `0`,
slot still `0`).  The record measurement therefore SELECTS: its `1` branch is exactly `A`, where
the fixup runs and `X qc` returns the carry to `|0⟩`; its `0` branch is exactly `B`, where the
carry is already `|0⟩`.  Both branches end clean — which is the whole point of a measured
uncomputation, and is why the two-term mixture of `MeasAdderState` §X3 has ONE qubit content. -/
theorem zeroAt_release_into (dim qc sl : Nat) (hqs : qc ≠ sl) (Pc : BaseCom dim)
    (hP : ∀ σ : DensityMat dim, OneAt dim qc σ → OneAt dim qc (c_eval Pc σ))
    (ρ : DensityMat dim) (hρ : ZeroAt dim sl ρ) :
    ZeroAt dim qc
      (c_eval (Com.useq (Com.embedU (BaseUCom.H qc))
        (Com.useq (Com.meas qc (Com.embedU (BaseUCom.X sl)) Com.cskip)
          (Com.meas sl (Com.useq Pc (Com.embedU (BaseUCom.X qc))) Com.cskip))) ρ) := by
  have hsq : sl ≠ qc := Ne.symm hqs
  have h1 : ZeroAt dim sl (c_eval (Com.embedU (BaseUCom.H qc) : BaseCom dim) ρ) :=
    zeroAt_embedU_fresh dim sl (BaseUCom.H qc) hsq ρ hρ
  set σ1 : DensityMat dim := c_eval (Com.embedU (BaseUCom.H qc) : BaseCom dim) ρ with hσ1
  set M : DensityMat dim := proj qc dim true * σ1 * (proj qc dim true)ᴴ with hMdef
  set B : DensityMat dim := proj qc dim false * σ1 * (proj qc dim false)ᴴ with hBdef
  set A : DensityMat dim := uc_eval (BaseUCom.X sl : BaseUCom dim) * M
      * (uc_eval (BaseUCom.X sl : BaseUCom dim))ᴴ with hAdef
  have hMqc : OneAt dim qc M := projAt_self dim qc true σ1
  have hMsl : ZeroAt dim sl M := projAt_conj_proj dim sl qc false true hsq σ1 h1
  have hBqc : ZeroAt dim qc B := projAt_self dim qc false σ1
  have hBsl : ZeroAt dim sl B := projAt_conj_proj dim sl qc false false hsq σ1 h1
  have hAqc : OneAt dim qc A :=
    projAt_conj_comm dim qc true (uc_eval (BaseUCom.X sl : BaseUCom dim))
      (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh qc (BaseUCom.X sl) hqs _) M hMqc
  have hAsl : OneAt dim sl A := by
    show proj sl dim true * (uc_eval (BaseUCom.X sl : BaseUCom dim) * M
        * (uc_eval (BaseUCom.X sl : BaseUCom dim))ᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_true_X dim sl,
      Matrix.mul_assoc (uc_eval (BaseUCom.X sl : BaseUCom dim)) (proj sl dim false) M]
    show uc_eval (BaseUCom.X sl : BaseUCom dim) * (proj sl dim false * M)
        * (uc_eval (BaseUCom.X sl : BaseUCom dim))ᴴ = _
    rw [hMsl]
  have hsplit1 : proj sl dim true * (A + B) * (proj sl dim true)ᴴ
      = proj sl dim true * A * (proj sl dim true)ᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, projAt_kill dim sl false true (by simp) B hBsl, add_zero]
  have hsplit0 : proj sl dim false * (A + B) * (proj sl dim false)ᴴ
      = proj sl dim false * B * (proj sl dim false)ᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, projAt_kill dim sl true false (by simp) A hAsl, zero_add]
  have hT1 : OneAt dim qc (proj sl dim true * A * (proj sl dim true)ᴴ) :=
    projAt_conj_proj dim qc sl true true hqs A hAqc
  have hT0 : ZeroAt dim qc (proj sl dim false * B * (proj sl dim false)ᴴ) :=
    projAt_conj_proj dim qc sl false false hqs B hBqc
  show ZeroAt dim qc
    (c_eval (Com.useq Pc (Com.embedU (BaseUCom.X qc)))
        (proj sl dim true * (A + B) * (proj sl dim true)ᴴ)
      + c_eval Com.cskip (proj sl dim false * (A + B) * (proj sl dim false)ᴴ))
  rw [hsplit1, hsplit0]
  refine zeroAt_add dim qc _ _ ?_ hT0
  have hfix := hP _ hT1
  show proj qc dim false * (uc_eval (BaseUCom.X qc : BaseUCom dim)
      * c_eval Pc (proj sl dim true * A * (proj sl dim true)ᴴ)
      * (uc_eval (BaseUCom.X qc : BaseUCom dim))ᴴ) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_false_X dim qc,
    Matrix.mul_assoc (uc_eval (BaseUCom.X qc : BaseUCom dim)) (proj qc dim true)
      (c_eval Pc (proj sl dim true * A * (proj sl dim true)ᴴ)), hfix]
  rfl

/-! ## §1. THE FIXUP PRESERVES `OneAt` AT ITS OWN CARRY WIRE -/

theorem is_fresh_controlled_Rz (dim q r t : Nat) (lam : ℝ) (hr : q ≠ r) (ht : q ≠ t) :
    BaseUCom.is_fresh q (BaseUCom.controlled_Rz r t lam : BaseUCom dim) :=
  ⟨hr, ⟨hr, ht⟩, ht, ⟨hr, ht⟩, ht⟩

theorem oneAt_maFix (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off q : Nat) (r t : GExpr)
    (hr : q ≠ off + r.eval env aenv) (ht : q ≠ off + t.eval env aenv)
    (Pc : BaseCom dim) (hPc : (maFix r t).toBaseCom aenv dim env off = some Pc)
    (σ : DensityMat dim) (h : OneAt dim q σ) : OneAt dim q (c_eval Pc σ) := by
  rw [maFix_toBaseCom dim aenv env off r t] at hPc
  cases Option.some.inj hPc
  exact oneAt_embedU_fresh dim q (BaseUCom.X (off + t.eval env aenv)) ht _
    (oneAt_embedU_fresh dim q
        (BaseUCom.controlled_Rz (off + r.eval env aenv) (off + t.eval env aenv)
          (-(Real.pi / (2 : ℝ) ^ ((GExpr.lit 0).eval env aenv))))
        (is_fresh_controlled_Rz dim q _ _ _ hr ht) _
      (oneAt_embedU_fresh dim q (BaseUCom.X (off + t.eval env aenv)) ht σ h))

/-! ## §2. THE CLEARING PREDICATE

⚠⚠ **`CZc` GREW A SECOND WIRE ON 2026-08-18, AND THAT IS A SPEC-LEVEL CHANGE, NOT A PROOF DETAIL.**
It used to read "`c` drives wire `q` to `|0⟩` FROM EVERY input state".  That is FALSE of the
shipped release now that the lowering honours `Circ.measure`'s record index: on an input whose
record slot already holds `1` the release's two branches swap and the carry ends at `|1⟩`
(`zeroAt_release_into`'s docstring).  ⇒ the predicate carries the RECORD SLOT `sl` its release
writes, and its inputs are the states that are clean there.  Everything downstream — `A2`, and the
`A` line of `SPECS.md` §3 — is restated to match. -/

/-- `c` drives wire `q` to `|0⟩` from every input whose RECORD SLOT `sl` starts at `|0⟩`. -/
def CZc (dim q sl : Nat) (aenv : ArrEnv) (lenv : VarEnv) (c : Circ) : Prop :=
  ∀ C : BaseCom dim, c.toBaseCom aenv dim lenv 0 = some C →
    ∀ ρ : DensityMat dim, ZeroAt dim sl ρ → ZeroAt dim q (c_eval C ρ)

/-- ⚠ The prefix must now PRESERVE the record slot's cleanliness — `KZ dim sl` — where before it
    needed no hypothesis at all.  That is the composition rule the record change costs. -/
theorem cz_seq_right {dim q sl : Nat} {aenv : ArrEnv} {lenv : VarEnv} {a b : Circ}
    (ha : KZ dim sl aenv lenv 0 a) (hb : CZc dim q sl aenv lenv b) :
    CZc dim q sl aenv lenv (a ⨾ b) := by
  intro C hC ρ hρ
  obtain ⟨Ca, Cb, hA, hB, rfl⟩ := lower_seq_inv aenv hC
  exact hb Cb hB _ (ha Ca hA ρ hρ)

theorem cz_seq_left {dim q sl : Nat} {aenv : ArrEnv} {lenv : VarEnv} {a b : Circ}
    (ha : CZc dim q sl aenv lenv a) (hb : KZ dim q aenv lenv 0 b) :
    CZc dim q sl aenv lenv (a ⨾ b) := by
  intro C hC ρ hρ
  obtain ⟨Ca, Cb, hA, hB, rfl⟩ := lower_seq_inv aenv hC
  exact hb Cb hB _ (ha Ca hA ρ hρ)

theorem cz_unrollAsc {dim q sl : Nat} {aenv : ArrEnv} {lenv : VarEnv} {g : Nat → Circ} :
    ∀ (m k0 : Nat), k0 < m → CZc dim q sl aenv lenv (g k0) →
      (∀ k, k < k0 → KZ dim sl aenv lenv 0 (g k)) →
      (∀ k, k0 < k → k < m → KZ dim q aenv lenv 0 (g k)) →
        CZc dim q sl aenv lenv (FormalRV.Lang.unrollAsc g m) := by
  intro m
  induction m with
  | zero => intro k0 hk0 _ _ _; exact absurd hk0 (by omega)
  | succ m ih =>
      intro k0 hk0 hcz hbefore hkz
      rw [FormalRV.Lang.unrollAsc_succ]
      rcases Nat.lt_or_ge k0 m with h | h
      · exact cz_seq_left (ih k0 h hcz hbefore (fun k h1 h2 => hkz k h1 (by omega)))
          (hkz m h (by omega))
      · have hm : k0 = m := by omega
        subst hm
        exact cz_seq_right (kz_unrollAsc _ (fun k hk => hbefore k hk)) hcz

/-! ## §3. THE RELEASE CELL, BOTH WAYS

⚠ The cell is `mxIntoCell` now, not `mxRzCell`: `H c ⨾ (measure c s ⨾ cif s (P ⨾ X c))` with `s` a
REAL record slot.  `mxRzCell` is the `s := c` aliased special case and is what the pre-2026-08-18
program emitted. -/

theorem mxIntoCell_maFix_toBaseCom (dim : Nat) (aenv : ArrEnv) (lenv : VarEnv)
    (qc sl qr qt : Nat) :
    (mxIntoCell (GExpr.lit qc) (GExpr.lit sl)
        (maFix (GExpr.lit qr) (GExpr.lit qt))).toBaseCom aenv dim lenv 0
      = some (Com.useq (Com.embedU (BaseUCom.H qc))
          (Com.useq (Com.meas qc (Com.embedU (BaseUCom.X sl)) Com.cskip)
            (Com.meas sl
              (Com.useq
                (Com.useq (Com.embedU (BaseUCom.X qt))
                  (Com.useq
                    (Com.embedU (BaseUCom.controlled_Rz qr qt
                      (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                    (Com.embedU (BaseUCom.X qt))))
                (Com.embedU (BaseUCom.X qc)))
              Com.cskip))) := by
  have h := mxIntoCell_toBaseCom dim aenv lenv (GExpr.lit qc) (GExpr.lit sl)
    (maFix (GExpr.lit qr) (GExpr.lit qt)) _
    (maFix_toBaseCom dim aenv lenv 0 (GExpr.lit qr) (GExpr.lit qt))
  simpa only [Nat.zero_add] using h

/-- ★★★★★ **THE RELEASE OF CARRY `i` CLEARS CARRY `i`, FOR EVERY RECORD-CLEAN INPUT.** -/
theorem cz_release_cell (dim : Nat) (aenv : ArrEnv) (lenv : VarEnv) (i sl : Nat)
    (hsc : 3*i+2 ≠ sl) :
    CZc dim (3*i+2) sl aenv lenv
      (mxIntoCell (GExpr.lit (3*i+2)) (GExpr.lit sl)
        (maFix (GExpr.lit (3*i)) (GExpr.lit (3*i+1)))) := by
  intro C hC ρ hρ
  rw [mxIntoCell_maFix_toBaseCom dim aenv lenv (3*i+2) sl (3*i) (3*i+1)] at hC
  cases Option.some.inj hC
  refine zeroAt_release_into dim (3*i+2) sl hsc _ (fun σ hσ => ?_) ρ hρ
  refine oneAt_maFix dim aenv lenv 0 (3*i+2) (GExpr.lit (3*i)) (GExpr.lit (3*i+1))
    (by show 3*i+2 ≠ 0 + (3*i); omega) (by show 3*i+2 ≠ 0 + (3*i+1); omega)
    _ ?_ σ hσ
  rw [maFix_toBaseCom dim aenv lenv 0 (GExpr.lit (3*i)) (GExpr.lit (3*i+1))]
  simp only [Nat.zero_add]
  rfl

/-- The same cell, at a FOREIGN wire: it preserves `ZeroAt`.  ⚠ The record slot is now a fourth
    wire to be foreign to. -/
theorem kz_release_cell (dim q : Nat) (aenv : ArrEnv) (lenv : VarEnv) (qc sl qr qt : Nat)
    (hc : q ≠ qc) (hs : q ≠ sl) (hr : q ≠ qr) (ht : q ≠ qt) :
    KZ dim q aenv lenv 0
      (mxIntoCell (GExpr.lit qc) (GExpr.lit sl) (maFix (GExpr.lit qr) (GExpr.lit qt))) := by
  intro C hC
  rw [mxIntoCell_maFix_toBaseCom dim aenv lenv qc sl qr qt] at hC
  cases Option.some.inj hC
  refine pz_useq (pz_embedU (BaseUCom.H qc) hc)
    (pz_useq (pz_meas hc (pz_embedU (BaseUCom.X sl) hs) (pz_cskip dim q)) ?_)
  refine pz_meas (m := sl) hs ?_ (pz_cskip dim q)
  refine pz_useq (pz_useq (pz_embedU (BaseUCom.X qt) ht)
    (pz_useq (pz_embedU _ (is_fresh_controlled_Rz dim q qr qt _ hr ht))
      (pz_embedU (BaseUCom.X qt) ht)))
    (pz_embedU (BaseUCom.X qc) hc)

/-! ## §4. THE RELEASE ON THE ELABORATE -/

theorem kzCX {dim q : Nat} (aenv : ArrEnv) (lenv : VarEnv) (a b : GExpr) (x y : Nat)
    (hx : a.eval lenv aenv = x) (hy : b.eval lenv aenv = y) (hqx : q ≠ x) (hqy : q ≠ y) :
    KZ dim q aenv lenv 0 (Circ.CX a b) := by
  refine kz_CX aenv lenv 0 a b ?_ ?_
  · rw [hx]; omega
  · rw [hy]; omega

/-- ★ The Toffoli leaf, which the FORWARD sweep needs and the reverse one never did. -/
theorem kzCCX {dim q : Nat} (aenv : ArrEnv) (lenv : VarEnv) (a b c : GExpr) (x y z : Nat)
    (hx : a.eval lenv aenv = x) (hy : b.eval lenv aenv = y) (hz : c.eval lenv aenv = z)
    (hqx : q ≠ x) (hqy : q ≠ y) (hqz : q ≠ z) :
    KZ dim q aenv lenv 0 (Circ.CCX a b c) := by
  intro C hC
  have h' : (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim
      (Gate.CCX (0 + a.eval lenv aenv) (0 + b.eval lenv aenv) (0 + c.eval lenv aenv)))
      : BaseCom dim) = C := Option.some.inj hC
  cases h'
  refine pz_embedU _ ?_
  show BaseUCom.is_fresh q (BaseUCom.CCX (0 + a.eval lenv aenv) (0 + b.eval lenv aenv)
    (0 + c.eval lenv aenv) : BaseUCom dim)
  refine BaseUCom.fresh_CCX_mp q _ _ _ ?_ ?_ ?_
  · rw [Nat.zero_add, hx]; omega
  · rw [Nat.zero_add, hy]; omega
  · rw [Nat.zero_add, hz]; omega

private theorem kz_elab_ite_pos {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (p : GPred) (a b : Circ) (hp : p.eval eenv aenv = true)
    (ha : KZ dim q aenv lenv 0 (elabAt genv aenv f eenv a)) :
    KZ dim q aenv lenv 0 (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) :=
  Exercise.Core.Ledger.elab_ite_pos (Q := fun c => KZ dim q aenv lenv 0 c)
    genv aenv f eenv a b hp ha

private theorem kz_elab_ite_neg {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (p : GPred) (a b : Circ) (hp : p.eval eenv aenv = false)
    (hbb : KZ dim q aenv lenv 0 (elabAt genv aenv f eenv b)) :
    KZ dim q aenv lenv 0 (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) :=
  Exercise.Core.Ledger.elab_ite_neg (Q := fun c => KZ dim q aenv lenv 0 c)
    genv aenv f eenv a b hp hbb

theorem cz_release {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (r t c sE : GExpr) (i sl : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) (hs : sE.eval eenv aenv = sl) (hsc : 3*i+2 ≠ sl) :
    CZc dim (3*i+2) sl aenv lenv (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c sE ⨾ Circ.cif sE
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t)) ⨾ Circ.X c)))) := by
  rw [release_elab_eq eenv f r t c sE, hr, ht, hc, hs]
  exact cz_release_cell dim aenv lenv i sl hsc

theorem kz_release {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (r t c sE : GExpr) (i sl : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) (hs : sE.eval eenv aenv = sl)
    (h0 : q ≠ 3*i) (h1 : q ≠ 3*i+1) (h2 : q ≠ 3*i+2) (h3 : q ≠ sl) :
    KZ dim q aenv lenv 0 (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c sE ⨾ Circ.cif sE
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t)) ⨾ Circ.X c)))) := by
  rw [release_elab_eq eenv f r t c sE, hr, ht, hc, hs]
  exact kz_release_cell dim q aenv lenv (3*i+2) sl (3*i) (3*i+1) h2 h3 h0 h1

/-! ## §4b. ★★ THE **FORWARD** SWEEP AT A FOREIGN WIRE

⚠ NEW 2026-08-18, AND IT IS THE PRICE OF THE RECORD.  Before, `cz_measAdderProg` could skip the
whole measurement-free prefix with `cz_seq_right`, which asked nothing of it.  `CZc` now carries a
record slot and the prefix has to PRESERVE that slot's `|0⟩` — so the prefix needs its own `KZ`
ledger.  Every gadget below is the `KZ` mirror of `MeasAdderState`'s `StL` entry, at the same fuel,
with one uniform side condition: the wire is above the gadget's own footprint. -/

theorem kz_gidneyFirst {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (mp : MapExpr) (hm : mp.isId = true) (hq : 4 < q) :
    KZ dim q aenv lenv 0 (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args mp)) := by
  obtain ⟨d, hfind, _, hbody⟩ := Exercise.Spec.MeasAdder.gidneyFirst_defines
  show KZ dim q aenv lenv 0 (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody]
  exact kz_seq (kz_seq (kzCCX aenv lenv _ _ _ 0 1 2 rfl rfl rfl (by omega) (by omega) (by omega))
      (kzCX aenv lenv _ _ 2 3 rfl rfl (by omega) (by omega)))
    (kzCX aenv lenv _ _ 2 4 rfl rfl (by omega) (by omega))

theorem kz_gidneyInterior {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i)
    (hq : 3*i+4 < q) :
    KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" [iE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyInterior_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" [iE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 4) eenv hfind [iE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi]
  exact kz_seq (kz_seq (kz_seq
      (kzCCX aenv lenv _ _ _ (3*i) (3*i+1) (3*i+2) rfl rfl rfl
        (by omega) (by omega) (by omega))
      (kzCX aenv lenv _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega)))
      (kzCX aenv lenv _ _ (3*i+2) (3*(i+1)) rfl rfl (by omega) (by omega)))
    (kzCX aenv lenv _ _ (3*i+2) (3*(i+1)+1) rfl rfl (by omega) (by omega))

theorem kz_gidneyLast {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i) (hi0 : i ≠ 0)
    (hq : 3*i+2 < q) :
    KZ dim q aenv lenv 0 (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" [iE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyLast_defines
  show KZ dim q aenv lenv 0 (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" [iE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 3 = f+2+1 from rfl]
  exact kz_seq
    (kzCCX aenv lenv _ _ _ (3*i) (3*i+1) (3*i+2) rfl rfl rfl (by omega) (by omega) (by omega))
    (kz_elab_ite_pos eenv lenv (f+1) _ _ _
      (show (GPred.nonzero (GExpr.lit i)).eval eenv aenv = true by
        show (i != 0) = true; simp [hi0])
      (kzCX aenv lenv _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega)))

theorem kz_gidneyForwardProp {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (mE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j : Nat)
    (hmE : mE.eval eenv aenv = j + 1) (hq : 3*j+4 < q) :
    KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyForwardProp_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show KZ dim q aenv lenv 0 (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+6) (("i", (0:Nat) + k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
          (Circ.call "gidneyFirst" [] MapExpr.idM)))
      (mE.eval eenv aenv - 0))
  rw [hmE, Nat.sub_zero]
  refine kz_unrollAsc _ (fun k hk => ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact kz_elab_ite_neg _ lenv (f+5) _ _ _ rfl
      (kz_gidneyFirst (("i", (0:Nat) + 0) :: eenv) lenv (f+1) _ _ rfl (by omega))
  · refine kz_elab_ite_pos _ lenv (f+5) _ _ _
      (show (GPred.nonzero (GExpr.var "i")).eval (("i", (0:Nat) + k) :: eenv) aenv = true by
        show ((0:Nat) + k != 0) = true; simp; omega)
      (kz_gidneyInterior (("i", (0:Nat) + k) :: eenv) lenv f _ _ rfl k ?_ (by omega))
    show (0:Nat) + k = k
    omega

theorem kz_gidneyForward {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2)
    (hq : 3*j+6 ≤ q) :
    KZ dim q aenv lenv 0 (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyForward_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine kz_seq (kz_gidneyForwardProp eenv lenv f _ _ rfl j ?_ (by omega))
    (kz_gidneyLast eenv lenv (f+4) _ _ rfl (j+1) ?_ (by omega) (by omega))
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega

theorem kz_finalCxCascade {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (nv : Nat) (hnE : nE.eval eenv aenv = nv)
    (hq : ∀ k, k < nv → 3*k+1 < q) :
    KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.finalCxCascade_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show KZ dim q aenv lenv 0 (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0))
  rw [Nat.sub_zero, hnE]
  refine kz_unrollAsc _ (fun k hk => ?_)
  rw [show (0:Nat) + k = k from Nat.zero_add k]
  exact kzCX aenv lenv _ _ (3*k) (3*k+1) rfl rfl (by have := hq k hk; omega)
    (by have := hq k hk; omega)

/-! ## §5. THE PER-GADGET LEDGER -/

theorem cz_gidneyMeasFirstRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (cb : Nat)
    (hcb : cbE.eval eenv aenv = cb) (hbnd : 4 < cb) :
    CZc dim 2 cb aenv lenv
      (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" [cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasFirstRev_defines
  show CZc dim 2 cb aenv lenv
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" [cbE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) eenv hfind [cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hcb, show f + 10 = f+8+1+1 from rfl]
  exact cz_seq_right (kzCX aenv lenv _ _ 2 4 rfl rfl (by omega) (by omega))
    (cz_seq_right (kzCX aenv lenv _ _ 2 3 rfl rfl (by omega) (by omega))
      (cz_release eenv lenv f _ _ _ _ 0 cb rfl rfl rfl rfl (by omega)))

theorem kz_gidneyMeasFirstRev {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (cb : Nat)
    (hcb : cbE.eval eenv aenv = cb) (hq : 4 < q) (hqs : q ≠ cb) :
    KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" [cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasFirstRev_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" [cbE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) eenv hfind [cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hcb, show f + 10 = f+8+1+1 from rfl]
  exact kz_seq (kzCX aenv lenv _ _ 2 4 rfl rfl (by omega) (by omega))
    (kz_seq (kzCX aenv lenv _ _ 2 3 rfl rfl (by omega) (by omega))
      (kz_release eenv lenv f _ _ _ _ 0 cb rfl rfl rfl rfl (by omega) (by omega) (by omega) hqs))

theorem cz_gidneyMeasInteriorRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i cb : Nat)
    (hi : iE.eval eenv aenv = i) (hcb : cbE.eval eenv aenv = cb) (hbnd : 3*i+4 < cb) :
    CZc dim (3*i+2) (cb + i) aenv lenv
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasInteriorRev_defines
  show CZc dim (3*i+2) (cb + i) aenv lenv
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hcb, show f + 11 = f+8+1+1+1 from rfl]
  exact cz_seq_right
      (kzCX aenv lenv _ _ (3*i+2) (3*(i+1)+1) rfl rfl (by omega) (by omega))
    (cz_seq_right (kzCX aenv lenv _ _ (3*i+2) (3*(i+1)) rfl rfl (by omega) (by omega))
      (cz_seq_right (kzCX aenv lenv _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega))
        (cz_release eenv lenv f _ _ _ _ i (cb + i) rfl rfl rfl rfl (by omega))))

theorem kz_gidneyMeasInteriorRev {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i cb : Nat)
    (hi : iE.eval eenv aenv = i) (hcb : cbE.eval eenv aenv = cb) (hq : 3*i+4 < q)
    (hqs : q ≠ cb + i) :
    KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasInteriorRev_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hcb, show f + 11 = f+8+1+1+1 from rfl]
  exact kz_seq (kzCX aenv lenv _ _ (3*i+2) (3*(i+1)+1) rfl rfl (by omega) (by omega))
    (kz_seq (kzCX aenv lenv _ _ (3*i+2) (3*(i+1)) rfl rfl (by omega) (by omega))
      (kz_seq (kzCX aenv lenv _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega))
        (kz_release eenv lenv f _ _ _ _ i (cb + i) rfl rfl rfl rfl
          (by omega) (by omega) (by omega) hqs)))

theorem cz_gidneyMeasLastRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i cb : Nat)
    (hi : iE.eval eenv aenv = i) (hcb : cbE.eval eenv aenv = cb) (hbnd : 3*i+2 < cb) :
    CZc dim (3*i+2) (cb + i) aenv lenv
      (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasLastRev_defines
  show CZc dim (3*i+2) (cb + i) aenv lenv
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hcb, show f + 9 = f+8+1 from rfl]
  refine cz_seq_right ?_ (cz_release eenv lenv f _ _ _ _ i (cb + i) rfl rfl rfl rfl (by omega))
  exact Exercise.Core.Ledger.elab_ite_any (Q := fun c => KZ dim (cb + i) aenv lenv 0 c)
    genv aenv (f+7) eenv _ _ _
    (kzCX aenv lenv _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega))
    (kz_skip aenv lenv 0)

theorem kz_gidneyMeasLastRev {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i cb : Nat)
    (hi : iE.eval eenv aenv = i) (hcb : cbE.eval eenv aenv = cb) (hq : 3*i+2 < q)
    (hqs : q ≠ cb + i) :
    KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasLastRev_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hcb, show f + 9 = f+8+1 from rfl]
  refine kz_seq ?_ (kz_release eenv lenv f _ _ _ _ i (cb + i) rfl rfl rfl rfl
    (by omega) (by omega) (by omega) hqs)
  exact Exercise.Core.Ledger.elab_ite_any (Q := fun c => KZ dim q aenv lenv 0 c)
    genv aenv (f+7) eenv _ _ _
    (kzCX aenv lenv _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega))
    (kz_skip aenv lenv 0)

/-! ## §6. THE REVERSE SWEEP, AT EVERY CARRY -/

theorem cz_gidneyMeasReverse {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j cb : Nat)
    (hnE : nE.eval eenv aenv = j + 2) (hcb : cbE.eval eenv aenv = cb) (hcbn : 3*j+6 ≤ cb)
    (i : Nat) (hi : i < j + 2) :
    CZc dim (3*i+2) (cb + i) aenv lenv
      (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasReverse_defines
  have hloopKZ : ∀ q : Nat, 3*j+4 < q → (∀ k, k < j → q ≠ cb + (j - k)) → KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 13) eenv
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))) := by
    intro q hq hqs
    rw [show f + 13 = f+12+1 from rfl, FormalRV.Lang.elab_forRange, hnE]
    show KZ dim q aenv lenv 0 (FormalRV.Lang.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))
        (j + 2 - 2 - 0))
    rw [show j + 2 - 2 - 0 = j from by omega]
    refine kz_unrollAsc _ (fun k hk => ?_)
    refine kz_gidneyMeasInteriorRev _ lenv f _ _ _ rfl (j - k) cb ?_ hcb (by omega) (hqs k hk)
    show j + 2 - 2 - (0 + k) = j - k
    omega
  have hloopCZ : ∀ i' : Nat, 1 ≤ i' → i' ≤ j → CZc dim (3*i'+2) (cb + i') aenv lenv
      (elabAt genv aenv (f + 13) eenv
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))) := by
    intro i' h1 h2
    rw [show f + 13 = f+12+1 from rfl, FormalRV.Lang.elab_forRange, hnE]
    show CZc dim (3*i'+2) (cb + i') aenv lenv (FormalRV.Lang.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))
        (j + 2 - 2 - 0))
    rw [show j + 2 - 2 - 0 = j from by omega]
    refine cz_unrollAsc j (j - i') (by omega) ?_ (fun k hk => ?_) (fun k hk1 hk2 => ?_)
    · refine cz_gidneyMeasInteriorRev _ lenv f _ _ _ rfl i' cb ?_ hcb (by omega)
      show j + 2 - 2 - (0 + (j - i')) = i'
      omega
    · refine kz_gidneyMeasInteriorRev _ lenv f _ _ _ rfl (j - k) cb ?_ hcb (by omega) (by omega)
      show j + 2 - 2 - (0 + k) = j - k
      omega
    · refine kz_gidneyMeasInteriorRev _ lenv f _ _ _ rfl (j - k) cb ?_ hcb (by omega) (by omega)
      show j + 2 - 2 - (0 + k) = j - k
      omega
  show CZc dim (3*i+2) (cb + i) aenv lenv
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  rcases Nat.lt_or_ge i (j+1) with hlt | hge
  · refine cz_seq_right ?_ ?_
    · refine kz_gidneyMeasLastRev eenv lenv (f+4) _ _ _ rfl (j+1) cb ?_ hcb (by omega) (by omega)
      show nE.eval eenv aenv - 1 = j + 1
      rw [hnE]; omega
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · refine cz_seq_right (hloopKZ (cb + 0) (by omega) (fun k hk => by omega)) ?_
        exact cz_gidneyMeasFirstRev eenv lenv (f+2) _ _ rfl cb hcb (by omega)
      · exact cz_seq_left (hloopCZ i hpos (by omega))
          (kz_gidneyMeasFirstRev eenv lenv (f+2) _ _ rfl cb hcb (by omega) (by omega))
  · have hij : i = j + 1 := by omega
    subst hij
    refine cz_seq_left ?_
      (kz_seq (hloopKZ _ (by omega) (fun k hk => by omega))
        (kz_gidneyMeasFirstRev eenv lenv (f+2) _ _ rfl cb hcb (by omega) (by omega)))
    refine cz_gidneyMeasLastRev eenv lenv (f+4) _ _ _ rfl (j+1) cb ?_ hcb (by omega)
    show nE.eval eenv aenv - 1 = j + 1
    omega

/-! ## §7. THE WHOLE PROGRAM -/

theorem cz_measAdderProg {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j cb : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2)
    (hcb : (GExpr.var "cb").eval eenv aenv = cb) (hcbn : 3*j+6 ≤ cb)
    (i : Nat) (hi : i < j + 2) :
    CZc dim (3*i+2) (cb + i) aenv lenv
      (elabAt genv aenv (f + 19) eenv Exercise.Programs.measAdder) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyAddMeasured_defines
  show CZc dim (3*i+2) (cb + i) aenv lenv (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.var "cb"] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact cz_seq_right
      (kz_gidneyForward eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn (by omega))
    (cz_seq_right
      (kz_finalCxCascade eenv lenv (f+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn
        (fun k hk => by omega))
      (cz_gidneyMeasReverse eenv lenv f (GExpr.var "n") (GExpr.var "cb") MapExpr.idM rfl
        j cb hn hcb hcbn i hi))


/-! ## §8. ★★★★★★ `A2`, `A`, AND THE INHABITED RECORD

⚠⚠⚠ **`A2`'s `∀ ρ` WITH NO PRECONDITION IS FALSE OF THE SHIPPED PROGRAM, AND THAT IS A SPEC
CHANGE, RECORDED HERE AND IN `MeasAdder.lean` §3.**  It was TRUE while the lowering discarded
`Circ.measure`'s record index: the release measured the carry INTO ITSELF, so the reset was
conditioned on the wire it reset and nothing about the input mattered.  With a real record slot the
reset is conditioned on the SLOT — and on a state whose slot already reads `1` the write XORs back
to `0`, the guard selects the other branch, and the carry ends at `|1⟩` in ALL of the weight.

⇒ `A2` carries the record contract, as `ZeroAt dim (cb+i) ρ` — the density-level form of "RECORDS
DEFAULT TO 0", written out as `proj (cb+i) dim false * ρ = ρ` so that `MeasAdder.lean` need not
import Grover for it.  ★ IT IS STILL A CHANNEL CLAIM: `ρ` is an arbitrary density matrix, not a
basis state and not a pure state, so `A2` remains strictly stronger than `A1` and remains true at a
strength where `S` is false.  What it is not is a claim about states the language itself forbids. -/

open FormalRV.BQAlgo (carry_idx)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open Exercise.Spec.MeasAdder (measAdder_W measAdder_A nOf cbOf lowerProg measAdder_A1_holds
  measAdderSpec_nineSlotsFilled measAdder_A2_gives_zero_born_probability measAdder_lowers_holds)

/-- **★★★★★★ `A2`, DISCHARGED.**  ∀ `dim`, ∀ `env` admitted by `W`, ∀ lowering `C`, ∀ `ρ` whose
RECORD SLOT `cb + i` starts at `|0⟩` — and no other precondition on `ρ` at all — and ∀ carry
`i < n`: the outcome-`1` component of carry `i` has zero weight. -/
theorem measAdder_A2_holds (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (C : BaseCom dim) (hC : lowerProg dim env = some C) :
    ∀ (ρ : DensityMat dim) (i : Nat), i < nOf env →
      proj (cbOf env + i) dim false * ρ = ρ →
        proj (carry_idx i) dim true * c_eval C ρ * (proj (carry_idx i) dim true)ᴴ = 0 := by
  intro ρ i hi hrec
  obtain ⟨hn2, hband, hsep, hcont⟩ := hw
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  have hcz : CZc dim (3*i+2) (cbOf env + i) [] env
      (elabAt genv [] (5 + 19) env Exercise.Programs.measAdder) :=
    cz_measAdderProg (dim := dim) (aenv := []) env env 5 j (cbOf env) hj rfl
      (by rw [hj] at hsep; omega) i (by omega)
  exact a2_of_zeroAt dim (carry_idx i) _ (hcz C hC ρ hrec)

/-- **★★★★★★ `measAdder_A`.**  `A1` (`MeasAdderClassical`, the per-branch half, now on the record
mixture) ∧ `A2` (above, the channel half, now on record-clean inputs). -/
theorem measAdder_A_holds :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env := by
  intro dim env hw C hC
  exact ⟨measAdder_A1_holds dim env hw C hC, measAdder_A2_holds dim env hw C hC⟩

/-- **★★★★★★ MEASADDER'S `GadgetSpec`, INHABITED.**  No hypothesis left. -/
noncomputable def measAdderSpecProved : Exercise.Spec.GadgetSpec :=
  measAdderSpec_nineSlotsFilled measAdder_A_holds

/-- ★ …and it is about THIS circuit, at THIS gadget environment and THIS fuel. -/
theorem measAdderSpecProved_pins :
    measAdderSpecProved.prog = Exercise.Programs.measAdder
      ∧ measAdderSpecProved.genv = FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets
      ∧ measAdderSpecProved.fuel [] = 24 :=
  ⟨rfl, rfl, rfl⟩

/-! ## §9. ANTI-VACUITY -/

/-- ★ CONTROL 1.  `A2` is guarded by `∀ C, lowerProg … = some C → …`; at EVERY `W`-admitted point
that lowering EXISTS, so the implication is discharged against a real `C`, never against `none`.
⚠ Re-pointed 2026-08-18 from `StL_measAdderProg`, which was DELETED when `MeasAdderState` refuted
the pure-state ledger for the release; `measAdder_lowers_holds` is the shipped structural
witness. -/
theorem measAdder_A_premise_is_satisfiable (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env) :
    ∃ C : BaseCom dim, lowerProg dim env = some C := by
  obtain ⟨C, hC, _⟩ := measAdder_lowers_holds dim env hw
  exact ⟨C, hC⟩

/-- ★ CONTROL 2.  `A2`'s new precondition is SATISFIABLE, and by the canonical input: the encoder
`adder_input_F n a b` is `false` at every wire `≥ 3n`, and `W`'s separation clause puts the whole
record band there.  ⇒ the hypothesis does not empty the claim. -/
theorem measAdder_A2_precondition_holds_at_the_encoder (dim : Nat) (env : VarEnv)
    (hw : measAdder_W dim env) (a b i : Nat) (hi : i < nOf env) (hd : cbOf env + i < dim) :
    proj (cbOf env + i) dim false
        * FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
            (FormalRV.BQAlgo.adder_input_F (nOf env) a b) =
      FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
        (FormalRV.BQAlgo.adder_input_F (nOf env) a b) :=
  Exercise.Spec.Grover.zeroAt_pureOf dim (cbOf env + i) _ hd
    (Exercise.Spec.MeasAdder.adder_input_F_above_band (nOf env) a b (cbOf env + i)
      (by have := hw.2.2.1; omega))

/-- ★ CONTROL 3.  `A2` has the physical reading it claims, at EVERY carry and EVERY record-clean
input state: the Born probability of reading `1` on carry `i` is exactly `0`
(`CircBornRail.outcomeProb`, the repo's own definition). -/
theorem measAdder_A2_zero_born_at_every_carry (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (C : BaseCom dim) (hC : lowerProg dim env = some C) (ρ : DensityMat dim) (i : Nat)
    (hi : i < nOf env) (hrec : proj (cbOf env + i) dim false * ρ = ρ) :
    outcomeProb dim (c_eval C ρ) (carry_idx i) true = 0 :=
  measAdder_A2_gives_zero_born_probability (carry_idx i) (c_eval C ρ)
    (measAdder_A2_holds dim env hw C hC ρ i hi hrec)


/-! ## §V. THE VERIFIER GATE -/

#print axioms zeroAt_meas_fix_X
#print axioms zeroAt_release_into
#print axioms kz_gidneyForward
#print axioms kz_finalCxCascade
#print axioms cz_release_cell
#print axioms cz_measAdderProg
#print axioms measAdder_A2_holds
#print axioms measAdder_A_holds

end Exercise.Spec.MeasAdderAncilla

#verify_clean Exercise.Spec.MeasAdderAncilla.zeroAt_meas_fix_X
#verify_clean Exercise.Spec.MeasAdderAncilla.projAt_conj_proj
#verify_clean Exercise.Spec.MeasAdderAncilla.projAt_kill
#verify_clean Exercise.Spec.MeasAdderAncilla.proj_X_swap
-- ★★★★★★ the two-wire release: the carry is cleared, and it needs the record contract
#verify_clean Exercise.Spec.MeasAdderAncilla.zeroAt_release_into
-- ★ the FORWARD sweep at a foreign wire — new, and the price of the record
#verify_clean Exercise.Spec.MeasAdderAncilla.kz_gidneyFirst
#verify_clean Exercise.Spec.MeasAdderAncilla.kz_gidneyInterior
#verify_clean Exercise.Spec.MeasAdderAncilla.kz_gidneyLast
#verify_clean Exercise.Spec.MeasAdderAncilla.kz_gidneyForwardProp
#verify_clean Exercise.Spec.MeasAdderAncilla.kz_gidneyForward
#verify_clean Exercise.Spec.MeasAdderAncilla.kz_finalCxCascade
#verify_clean Exercise.Spec.MeasAdderAncilla.kz_gidneyMeasLastRev
#verify_clean Exercise.Spec.MeasAdderAncilla.oneAt_maFix
#verify_clean Exercise.Spec.MeasAdderAncilla.a2_of_zeroAt
#verify_clean Exercise.Spec.MeasAdderAncilla.cz_release_cell
#verify_clean Exercise.Spec.MeasAdderAncilla.kz_release_cell
#verify_clean Exercise.Spec.MeasAdderAncilla.cz_unrollAsc
#verify_clean Exercise.Spec.MeasAdderAncilla.cz_gidneyMeasReverse
#verify_clean Exercise.Spec.MeasAdderAncilla.cz_measAdderProg
-- ★★★★★★ the three deliverables
#verify_clean Exercise.Spec.MeasAdderAncilla.measAdder_A2_holds
#verify_clean Exercise.Spec.MeasAdderAncilla.measAdder_A_holds
#verify_clean Exercise.Spec.MeasAdderAncilla.measAdderSpecProved
-- ★ the slot pin: this is what proves the record is about THIS program, at THIS genv and fuel
#verify_clean Exercise.Spec.MeasAdderAncilla.measAdderSpecProved_pins
-- ★ anti-vacuity
#verify_clean Exercise.Spec.MeasAdderAncilla.measAdder_A_premise_is_satisfiable
#verify_clean Exercise.Spec.MeasAdderAncilla.measAdder_A2_precondition_holds_at_the_encoder
#verify_clean Exercise.Spec.MeasAdderAncilla.measAdder_A2_zero_born_at_every_carry
