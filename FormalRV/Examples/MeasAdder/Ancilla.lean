/-
  FormalRV.Examples.MeasAdder.Ancilla — ★★★★★★ **`A2` IS DISCHARGED AT THE SLOT THE PROGRAM ACTUALLY
  WRITES.  ⚠⚠⚠ `measAdder_A` AND `measAdderSpecProved` ARE WITHDRAWN — the record's `A2` CLAUSE IS
  FALSE UNDER THE 2026-08-19 SLOT ALLOCATION.  MeasAdder is 9/10 + 1 REFUTED, not 10/10.**

  ## ⚠⚠⚠ 2026-08-19 — READ §8a BEFORE ANYTHING ELSE IN THIS FILE

  Two program-layer changes landed under this file on the same day.  The first is bookkeeping; the
  second cost the column its headline.

  **(1) `cb` LEFT `MeasAdderLegacy.prog`'s `params`.**  A program's slot `c[j]` IS record wire
  `qubits + j`, so the base a program hands its callee must be its OWN declared qubit width.
  `FormalRV.QParamSpec.Programs.measAdder` is now `call "gidneyAddMeasured" [.var "n", .mul (.lit 3) (.var "n")]`
  (`FormalRV.Examples.MeasAdder.Spec.measAdder_is_the_call`).  ⇒ §7's `cz_measAdderProg` LOST its `∀ cb` and its
  `hcb : (GExpr.var "cb").eval … = cb`.  ⚠ Keeping that hypothesis would have been the vacuity
  trap in its exact measured form: `GExpr.eval`'s var arm returns `0` for an UNBOUND variable, so
  `hcb` would have forced `cb = 0` and, with `hcbn : 3j+6 ≤ cb`, become CONTRADICTORY — a green
  theorem about nothing.  The base is DERIVED (`3·(j+2)`) instead.

  **(2) THE RECORD SLOTS ARE ALLOCATED IN TIME ORDER, SO THE SLOT-TO-CARRY MAP REVERSED.**
  `gidneyMeasReverse` runs cell `n−1` first and cell `0` last, and now hands each cell THE SLOT it
  is to write (`cb` to Last, `cb+1+k` to interior trip `k`, `(cb+n)−1` to First) instead of a base
  each cell offsets by its own index.  ⇒ **the release of carry `i` writes slot `cb + (n − 1 − i)`**,
  where it wrote `cb + i` before.  What that moved here:
  * §5: `cz_gidneyMeasInteriorRev` / `cz_gidneyMeasLastRev` claim `CZc dim (3i+2) cb`, not
    `CZc … (cb + i)`; the two `kz_` side conditions read `q ≠ cb`.  `cz_gidneyMeasFirstRev` did NOT
    move (it always took a bare slot) — its CALLER did.
  * §6/§7: the slot is carried as a variable `sl` with the subtraction-free equation
    `sl + i = cb + n − 1`, so no ℕ-subtraction can truncate inside a statement.
  * §8: `measAdder_A2_holds`'s precondition is now `ZeroAt dim (cb + (n − 1 − i)) ρ`.
  * §8a: **`measAdder_A` (`MeasAdder.lean:749-751`) still ties the slot to `i` as `cb + i`, which
    is now FALSE at every `i` with `2i ≠ n−1` — refuted at `n = 2, dim = 8, i = 0` in §8a.**  I
    cannot repair it: it is another lane's file.  `measAdder_A_holds`, `measAdderSpecProved` and
    `measAdderSpecProved_pins` are therefore WITHDRAWN, with the one-token upstream fix and the
    two theorems that discharge either form of it recorded in §8a.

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
  `lower_seq_inv` and the four `pz_*` leaves are `FormalRV.Examples.Grover.Ancilla`'s, imported.  The
  only new predicate is `CZc` ("clears `q` from EVERY input"), with three composition rules:
  `CZc b → CZc (a ⨾ b)`, `CZc a → KZ b → CZc (a ⨾ b)`, and `cz_unrollAsc` (one distinguished trip
  clears, every LATER trip preserves).
  ★ Importing Grover's column costs nothing: `FormalRV.Examples.MeasAdder.Resource` already imports
  `FormalRV.Examples.Grover.Spec`, so `Grover.olean` was in MeasAdder's closure before this file existed.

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
import FormalRV.Examples.MeasAdder.Classical
import FormalRV.Examples.Grover.Ancilla
import FormalRV.Verifier.ProofGate
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000

-- ⚠ A `theorem SENTINEL : (1:Nat) = 2 := rfl` sat here for every verification run of this file and
-- ERRORED every time; it is removed only so the shipped file is EXIT=0.

namespace FormalRV.Examples.MeasAdder.Ancilla

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.CircMzFragment (mxRzCell)
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt zeroAt_add zeroAt_embedU_fresh)
open FormalRV.QParamSpec.BasisAncillaFreshness (PZ KZ EZ pz_cskip pz_useq pz_embedU pz_meas lower_seq_inv lower_cif_inv kz_skip kz_seq kz_unrollAsc kz_X kz_H kz_CX kz_measure kz_cif ez_unrollAsc_release)
open FormalRV.Examples.MeasAdder.Spec (genv maFix maFix_toBaseCom release_elab_eq mxIntoCell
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

/-- ★★ **`X` TURNS A `|1⟩` SUPPORT INTO A `|0⟩` SUPPORT.**  The one-line fact every fixup ends in,
    factored out so the release rule below can be stated for an arbitrary fixup `F`. -/
theorem zeroAt_X_of_oneAt (dim qc : Nat) (σ : DensityMat dim) (h : OneAt dim qc σ) :
    ZeroAt dim qc (c_eval (Com.embedU (BaseUCom.X qc) : BaseCom dim) σ) := by
  show proj qc dim false * (uc_eval (BaseUCom.X qc : BaseUCom dim) * σ
      * (uc_eval (BaseUCom.X qc : BaseUCom dim))ᴴ) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_false_X dim qc,
    Matrix.mul_assoc (uc_eval (BaseUCom.X qc : BaseUCom dim)) (proj qc dim true) σ, h]
  rfl

/-- ★★★★★★ **THE RELEASE CELL RULE — measure into a CLEAN slot, then let the slot drive the fixup.**

⚠⚠ **THIS IS THE META-RULE, AND THE TWO SHIPPED RELEASE CELLS ARE ITS INSTANCES.**  It was written
because the tree had grown a second copy of the same 40-line argument for Grover's readout loop:
`zeroAt_release_into` (MeasAdder, with an `H` prefix and a `Pc` fixup) and `zeroAt_mzInto_cell`
(Grover, bare) differ ONLY in the fixup `F` and in what precedes them.  Both are now three lines.

**THE STATEMENT.**  Measure `qc` into slot `sl`; then measure `sl` and, on outcome `1`, run `F`.
If `F` clears a `|1⟩` carry, and the slot starts clean, `qc` ends at `|0⟩` — from EVERY input state
clean at `sl`.

**THE ARGUMENT, IN FOUR LINES.**  The carry measurement splits the state into `A` (carry `1`, and
`X sl` has just made the slot `1`) and `B` (carry `0`, slot still `0`).  The slot measurement
therefore SELECTS: its `1` branch is exactly `A`, where `F` runs and clears the carry; its `0`
branch is exactly `B`, where the carry is already `|0⟩`.  Both branches end clean.

⚠⚠ **`ZeroAt dim sl ρ` CANNOT BE DROPPED, AND `∀ ρ` IS FALSE WITHOUT IT.**  The cell used to alias
its record to the carry (`measure c c`), so the reset was conditioned on the very wire it reset and
no hypothesis was needed.  The lowering honours the record index now (`measure c s`), so on an input
whose slot already holds `1` the two branches SWAP: the write XORs back to `0`, the guard selects
the wrong branch, and the carry ends at `|1⟩` in ALL of the weight.  This is the density-level form
of the language's own "RECORDS DEFAULT TO 0" rule.
◻ OWED: that refutation is an ARGUMENT here, not a compiled control.  The witness is explicit —
`ρ = |qc=0, sl=1⟩⟨qc=0, sl=1|`, on which the `qc` measurement leaves `A = 0` and `B = ρ`, the `sl`
measurement then selects the `1` branch, and `F = X qc` drives the carry to `|1⟩` — so writing it
is instantiation, not discovery.  Do not cite this paragraph as machine-checked. -/
theorem zeroAt_release_cell (dim qc sl : Nat) (hqs : qc ≠ sl) (F : BaseCom dim)
    (hF : ∀ σ : DensityMat dim, OneAt dim qc σ → ZeroAt dim qc (c_eval F σ))
    (ρ : DensityMat dim) (hρ : ZeroAt dim sl ρ) :
    ZeroAt dim qc
      (c_eval (Com.useq (Com.meas qc (Com.embedU (BaseUCom.X sl)) Com.cskip)
        (Com.meas sl F Com.cskip)) ρ) := by
  have hsq : sl ≠ qc := Ne.symm hqs
  set M : DensityMat dim := proj qc dim true * ρ * (proj qc dim true)ᴴ with hMdef
  set B : DensityMat dim := proj qc dim false * ρ * (proj qc dim false)ᴴ with hBdef
  set A : DensityMat dim := uc_eval (BaseUCom.X sl : BaseUCom dim) * M
      * (uc_eval (BaseUCom.X sl : BaseUCom dim))ᴴ with hAdef
  have hMqc : OneAt dim qc M := projAt_self dim qc true ρ
  have hMsl : ZeroAt dim sl M := projAt_conj_proj dim sl qc false true hsq ρ hρ
  have hBqc : ZeroAt dim qc B := projAt_self dim qc false ρ
  have hBsl : ZeroAt dim sl B := projAt_conj_proj dim sl qc false false hsq ρ hρ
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
    (c_eval F (proj sl dim true * (A + B) * (proj sl dim true)ᴴ)
      + c_eval Com.cskip (proj sl dim false * (A + B) * (proj sl dim false)ᴴ))
  rw [hsplit1, hsplit0]
  exact zeroAt_add dim qc _ _ (hF _ hT1) hT0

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
          (Com.meas sl (Com.useq Pc (Com.embedU (BaseUCom.X qc))) Com.cskip))) ρ) :=
  zeroAt_release_cell dim qc sl hqs _
    (fun σ h => zeroAt_X_of_oneAt dim qc (c_eval Pc σ) (hP σ h))
    (c_eval (Com.embedU (BaseUCom.H qc) : BaseCom dim) ρ)
    (zeroAt_embedU_fresh dim sl (BaseUCom.H qc) (Ne.symm hqs) ρ hρ)

/-- ★★★ **THE READOUT CELL OF `Circ.mzInto` — the SAME rule, with no `H` and no fixup prefix.**

`Circ.mzInto q rec = measure q rec ⨾ cif rec (X q)` (`GateLang.lean:522`) lowers to exactly the
shape `zeroAt_release_cell` takes, at `F := X q`.  So Grover's readout loop and MeasAdder's
recorded release are **one theorem**, not two — which is the point of stating the rule.

⚠ THE `ZeroAt dim R ρ` HYPOTHESIS IS LOAD-BEARING, NOT BOOKKEEPING — the refutation is spelled out
on `zeroAt_release_cell`.  It is discharged for a *program* by the record band starting at `|0⟩`
(`Ket.toVec`'s ambient `fun _ => false`) plus the parser's own no-double-write check.
◻ OWED: a compiled negative control exhibiting the dirty-slot state whose carry ends at `|1⟩`.
Until it exists this paragraph is an ARGUMENT, not a machine-checked refutation. -/
theorem zeroAt_mzInto_cell (dim Q R : Nat) (hQR : Q ≠ R) (ρ : DensityMat dim)
    (hρ : ZeroAt dim R ρ) :
    ZeroAt dim Q
      (c_eval (Com.useq (Com.meas Q (Com.embedU (BaseUCom.X R)) Com.cskip)
        (Com.meas R (Com.embedU (BaseUCom.X Q)) Com.cskip)) ρ) :=
  zeroAt_release_cell dim Q R hQR _ (zeroAt_X_of_oneAt dim Q) ρ hρ

/-- ★★★★★ **`Circ.mzInto` IS AN `EZ` CELL — the rule meets the SURFACE SYNTAX.**

This is the arrow from `FormalRV.Examples.Grover.Ancilla.EZ` (the loop rule's premise) to the `.prog` language's own
readout statement.  `Circ.mzInto e c'` is what `measure i -> c[i]` + `when c[i]: X(i)` parses to
(`GateLang.lean:522`), so a lane that writes those two lines gets `EZ` with NO further argument —
only the wire-distinctness side condition, which the parser's own `checkFile` already enforces.

⚠ **AND IT IS THE NON-VACUITY WITNESS FOR `EZ`.**  A predicate on lowered circuits that nothing
inhabits would make `ez_unrollAsc_release` a rule about the empty set; this exhibits an inhabitant
that is a SHIPPED surface construct, not a hand-built term. -/
theorem ez_mzInto {dim : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (e c' : GExpr)
    (h : off + e.eval envL aenv ≠ c'.eval envL aenv) :
    EZ dim (off + e.eval envL aenv) (c'.eval envL aenv) aenv envL off (Circ.mzInto e c') := by
  intro C hC ρ hρ
  obtain ⟨Ca, Cb, hA, hB, rfl⟩ := lower_seq_inv aenv hC
  have hA' : (Com.meas (off + e.eval envL aenv)
      (Com.embedU (BaseUCom.X (c'.eval envL aenv))) Com.cskip : BaseCom dim) = Ca :=
    Option.some.inj hA
  obtain ⟨Cx, hCx, rfl⟩ := lower_cif_inv aenv hB
  have hCx' : (Com.embedU (BaseUCom.X (off + e.eval envL aenv)) : BaseCom dim) = Cx :=
    Option.some.inj hCx
  cases hA'
  cases hCx'
  exact zeroAt_mzInto_cell dim _ _ h ρ hρ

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

/-- `c` drives wire `q` to `|0⟩` from every input whose RECORD SLOT `sl` starts at `|0⟩`.

⚠⚠ **THIS IS NOW `FormalRV.Examples.Grover.Ancilla.EZ` AT `off := 0`, AND THAT MERGE WAS OWED.**  An adversarial audit
found `EZ` (added 2026-08-21) and `CZc` were CHARACTER-IDENTICAL bodies — two live rails for one
judgment, which `ONE CANONICAL PROOF PATH` forbids.  The author of `EZ` had the memory that says
*find the parametric calculus first* and did not apply it.

★ `EZ` is the general form because it carries the placement offset `off`, matching `KZ`'s signature;
`CZc` pinned it to `0`.  So the merge keeps the STRONGER statement and makes `CZc` a definitional
specialisation — `CZc … c` and `EZ … 0 c` are the same proposition up to delta, so every existing
`intro`/`show` against `CZc` still elaborates unchanged. -/
def CZc (dim q sl : Nat) (aenv : ArrEnv) (lenv : VarEnv) (c : Circ) : Prop :=
  EZ dim q sl aenv lenv 0 c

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
        CZc dim q sl aenv lenv (FormalRV.QParam.unrollAsc g m) :=
  -- ★ THE MERGE: this WAS a 12-line induction character-identical to `ez_unrollAsc_release`'s.
  -- It is now that rule, with the two preservation premises supplied in the other order —
  -- `ez_unrollAsc_release` takes (cell, AFTER, BEFORE); `cz_unrollAsc` took (cell, BEFORE, AFTER).
  fun m k0 hk0 hcell hbefore hafter =>
    ez_unrollAsc_release m k0 hk0 hcell hafter hbefore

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
  FormalRV.QParamSpec.Core.Ledger.elab_ite_pos (Q := fun c => KZ dim q aenv lenv 0 c)
    genv aenv f eenv a b hp ha

private theorem kz_elab_ite_neg {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (p : GPred) (a b : Circ) (hp : p.eval eenv aenv = false)
    (hbb : KZ dim q aenv lenv 0 (elabAt genv aenv f eenv b)) :
    KZ dim q aenv lenv 0 (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_neg (Q := fun c => KZ dim q aenv lenv 0 c)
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
  obtain ⟨d, hfind, _, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyFirst_defines
  show KZ dim q aenv lenv 0 (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody]
  exact kz_seq (kz_seq (kzCCX aenv lenv _ _ _ 0 1 2 rfl rfl rfl (by omega) (by omega) (by omega))
      (kzCX aenv lenv _ _ 2 3 rfl rfl (by omega) (by omega)))
    (kzCX aenv lenv _ _ 2 4 rfl rfl (by omega) (by omega))

theorem kz_gidneyInterior {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i)
    (hq : 3*i+4 < q) :
    KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" [iE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyInterior_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" [iE] mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 4) eenv hfind [iE] hm, hparams, hbody]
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
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyLast_defines
  show KZ dim q aenv lenv 0 (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" [iE] mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody]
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
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyForwardProp_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show KZ dim q aenv lenv 0 (FormalRV.QParam.unrollAsc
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
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyForward_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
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
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.finalCxCascade_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show KZ dim q aenv lenv 0 (FormalRV.QParam.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0))
  rw [Nat.sub_zero, hnE]
  refine kz_unrollAsc _ (fun k hk => ?_)
  rw [show (0:Nat) + k = k from Nat.zero_add k]
  exact kzCX aenv lenv _ _ (3*k) (3*k+1) rfl rfl (by have := hq k hk; omega)
    (by have := hq k hk; omega)

/-! ## §5. THE PER-GADGET LEDGER

## ★★★★★★ 2026-08-19 — **THE THREE CELLS TAKE A SLOT, NOT A BASE.  EVERY `cb + i` BELOW IS GONE.**

`GidneyPrograms.lean:245-284` changed under this file: each release cell used to compute its own
slot as `cb + i` from ITS OWN CELL INDEX, and the caller `gidneyMeasReverse` handed all three the
same base `cb`.  It now hands each cell THE SLOT IT IS TO WRITE — `cb` to `gidneyMeasLastRev`,
`cb+1+k` to interior trip `k`, `(cb+n)−1` to `gidneyMeasFirstRev` — and every cell writes the bare
`.var "cb"` it was handed.  ⇒ **slot `cb + k` is written by cell `n − 1 − k`**, the REVERSE of the
previous allocation (`MeasAdderStructure.gidneyMeasReverse_defines`' own note; MEASURED there and
in `MeasAdder.lean` §7's `measSlots` guards).

WHAT THAT MOVES HERE, and it is a STATEMENT change in each case, not a proof detail:
* `cz_gidneyMeasInteriorRev` / `cz_gidneyMeasLastRev` claimed `CZc dim (3i+2) (cb + i)`.  They now
  claim `CZc dim (3i+2) cb` — the cell clears its carry given ITS HANDED SLOT clean.  The `+ i` was
  the cell's own arithmetic and the cell no longer does any.
* `kz_gidneyMeasInteriorRev` / `kz_gidneyMeasLastRev`'s side condition `q ≠ cb + i` becomes `q ≠ cb`
  for the same reason.
* `cz_gidneyMeasFirstRev` **DID NOT MOVE** — it always took a bare slot (`measANDNRelease 0 1 2
  (.var "cb")`, cell `0`, so `cb + 0 = cb`).  Recorded so that "all three cells changed" is not
  inferred from the box above.  What moved is its CALLER: it is now handed `(cb+n)−1`, not `cb`.
⚠ None of these five is a PIN on the program: they are ∀-parametric in `cb`, and `cb` is still a
real parameter of the GADGETS even though it left `MeasAdderLegacy.prog`'s `params`.  They moved because
the GADGET moved, which is the only reason a parametric lemma may move. -/

/-- ★ The cell that releases carry `0` — and the ONE release lemma the 2026-08-19 slot reversal did
not touch, because this cell never offset its slot by an index.  ⚠ Its CALLER changed: it used to
be handed the record base `cb` and is now handed the TOP slot `(cb+n)−1`, since it measures LAST. -/
theorem cz_gidneyMeasFirstRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (cb : Nat)
    (hcb : cbE.eval eenv aenv = cb) (hbnd : 4 < cb) :
    CZc dim 2 cb aenv lenv
      (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" [cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyMeasFirstRev_defines
  show CZc dim 2 cb aenv lenv
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" [cbE] mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 10) eenv hfind [cbE] hm, hparams, hbody]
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
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyMeasFirstRev_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" [cbE] mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 10) eenv hfind [cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hcb, show f + 10 = f+8+1+1 from rfl]
  exact kz_seq (kzCX aenv lenv _ _ 2 4 rfl rfl (by omega) (by omega))
    (kz_seq (kzCX aenv lenv _ _ 2 3 rfl rfl (by omega) (by omega))
      (kz_release eenv lenv f _ _ _ _ 0 cb rfl rfl rfl rfl (by omega) (by omega) (by omega) hqs))

/-- ⚠ **`cb` IS THIS CELL'S SLOT, NOT A BASE IT OFFSETS** (2026-08-19).  The conclusion was
`CZc dim (3i+2) (cb + i)`; the `+ i` was arithmetic the cell did on its own index and the cell no
longer does any — `gidneyMeasReverse` hands it `cb+1+k` at trip `k` instead.  `hbnd` is unchanged:
it is what makes the handed slot foreign to the four wires this cell touches. -/
theorem cz_gidneyMeasInteriorRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i cb : Nat)
    (hi : iE.eval eenv aenv = i) (hcb : cbE.eval eenv aenv = cb) (hbnd : 3*i+4 < cb) :
    CZc dim (3*i+2) cb aenv lenv
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyMeasInteriorRev_defines
  show CZc dim (3*i+2) cb aenv lenv
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hcb, show f + 11 = f+8+1+1+1 from rfl]
  exact cz_seq_right
      (kzCX aenv lenv _ _ (3*i+2) (3*(i+1)+1) rfl rfl (by omega) (by omega))
    (cz_seq_right (kzCX aenv lenv _ _ (3*i+2) (3*(i+1)) rfl rfl (by omega) (by omega))
      (cz_seq_right (kzCX aenv lenv _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega))
        (cz_release eenv lenv f _ _ _ _ i cb rfl rfl rfl rfl (by omega))))

theorem kz_gidneyMeasInteriorRev {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i cb : Nat)
    (hi : iE.eval eenv aenv = i) (hcb : cbE.eval eenv aenv = cb) (hq : 3*i+4 < q)
    (hqs : q ≠ cb) :
    KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyMeasInteriorRev_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hcb, show f + 11 = f+8+1+1+1 from rfl]
  exact kz_seq (kzCX aenv lenv _ _ (3*i+2) (3*(i+1)+1) rfl rfl (by omega) (by omega))
    (kz_seq (kzCX aenv lenv _ _ (3*i+2) (3*(i+1)) rfl rfl (by omega) (by omega))
      (kz_seq (kzCX aenv lenv _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega))
        (kz_release eenv lenv f _ _ _ _ i cb rfl rfl rfl rfl
          (by omega) (by omega) (by omega) hqs)))

/-- ⚠ **`cb` IS THIS CELL'S SLOT, NOT A BASE IT OFFSETS** (2026-08-19) — the same change as
`cz_gidneyMeasInteriorRev`.  This cell measures FIRST in time, so `gidneyMeasReverse` hands it the
BOTTOM slot `cb` itself; the conclusion was `CZc dim (3i+2) (cb + i)` and the `+ i` is gone. -/
theorem cz_gidneyMeasLastRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i cb : Nat)
    (hi : iE.eval eenv aenv = i) (hcb : cbE.eval eenv aenv = cb) (hbnd : 3*i+2 < cb) :
    CZc dim (3*i+2) cb aenv lenv
      (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyMeasLastRev_defines
  show CZc dim (3*i+2) cb aenv lenv
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hcb, show f + 9 = f+8+1 from rfl]
  refine cz_seq_right ?_ (cz_release eenv lenv f _ _ _ _ i cb rfl rfl rfl rfl (by omega))
  exact FormalRV.QParamSpec.Core.Ledger.elab_ite_any (Q := fun c => KZ dim cb aenv lenv 0 c)
    genv aenv (f+7) eenv _ _ _
    (kzCX aenv lenv _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega))
    (kz_skip aenv lenv 0)

theorem kz_gidneyMeasLastRev {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i cb : Nat)
    (hi : iE.eval eenv aenv = i) (hcb : cbE.eval eenv aenv = cb) (hq : 3*i+2 < q)
    (hqs : q ≠ cb) :
    KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyMeasLastRev_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hcb, show f + 9 = f+8+1 from rfl]
  refine kz_seq ?_ (kz_release eenv lenv f _ _ _ _ i cb rfl rfl rfl rfl
    (by omega) (by omega) (by omega) hqs)
  exact FormalRV.QParamSpec.Core.Ledger.elab_ite_any (Q := fun c => KZ dim q aenv lenv 0 c)
    genv aenv (f+7) eenv _ _ _
    (kzCX aenv lenv _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega))
    (kz_skip aenv lenv 0)

/-! ## §6. THE REVERSE SWEEP, AT EVERY CARRY

## ★★★★★★ 2026-08-19 — **THE SLOT IS NOW `cb + (n − 1 − i)`, AND THIS IS WHERE IT IS DECIDED**

`gidneyMeasReverse` is the ONE gadget that does the slot arithmetic (`GidneyPrograms.lean:268-284`,
transcribed at `MeasAdderStructure.gidneyMeasReverse_defines`).  It runs cell `n−1` FIRST and cell
`0` LAST, and it now allocates in TIME order:

  `gidneyMeasLastRev (n−1)` ← slot `cb` │ interior trip `k` (cell `n−2−k`) ← slot `cb+1+k`
  │ `gidneyMeasFirstRev` (cell `0`) ← slot `(cb+n)−1`

Read against the cell index in the same line that is `slot(i) = cb + (n − 1 − i)`, the REVERSE of
the `slot(i) = cb + i` this theorem used to claim.

⚠ **THE SLOT IS CARRIED AS A VARIABLE `sl` WITH THE SUBTRACTION-FREE EQUATION `sl + i = cb + j + 1`
(`= cb + n − 1`), NOT AS THE ℕ-SUBTRACTION EXPRESSION.**  Two reasons, both load-bearing: `omega`
discharges every branch's side condition from it directly, and — the real one — a ℕ-subtraction
written into the STATEMENT truncates silently at `i > n−1`, so a caller that passed an out-of-range
carry would get a TRUE-but-meaningless instance at slot `cb`.  With the equation, `hi` and `hsl`
together pin `sl` to exactly one value for each admissible `i` and are jointly UNSATISFIABLE for
any other.  -/

theorem cz_gidneyMeasReverse {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j cb : Nat)
    (hnE : nE.eval eenv aenv = j + 2) (hcb : cbE.eval eenv aenv = cb) (hcbn : 3*j+6 ≤ cb)
    (i sl : Nat) (hi : i < j + 2) (hsl : sl + i = cb + j + 1) :
    CZc dim (3*i+2) sl aenv lenv
      (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyMeasReverse_defines
  have hloopKZ : ∀ q : Nat, 3*j+4 < q → (∀ k, k < j → q ≠ cb + 1 + k) → KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 13) eenv
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1)) (.var "k")]
            MapExpr.idM))) := by
    intro q hq hqs
    rw [show f + 13 = f+12+1 from rfl, FormalRV.QParam.elab_forRange, hnE]
    show KZ dim q aenv lenv 0 (FormalRV.QParam.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1)) (.var "k")]
            MapExpr.idM))
        (j + 2 - 2 - 0))
    rw [show j + 2 - 2 - 0 = j from by omega]
    refine kz_unrollAsc _ (fun k hk => ?_)
    refine kz_gidneyMeasInteriorRev _ lenv f _ _ _ rfl (j - k) (cb + 1 + k) ?_ ?_ (by omega)
      (hqs k hk)
    · show j + 2 - 2 - (0 + k) = j - k
      omega
    · show cbE.eval eenv aenv + 1 + ((0:Nat) + k) = cb + 1 + k
      omega
  have hloopCZ : ∀ i' sl' : Nat, 1 ≤ i' → i' ≤ j → sl' + i' = cb + j + 1 →
      CZc dim (3*i'+2) sl' aenv lenv
      (elabAt genv aenv (f + 13) eenv
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1)) (.var "k")]
            MapExpr.idM))) := by
    intro i' sl' h1 h2 hsl'
    rw [show f + 13 = f+12+1 from rfl, FormalRV.QParam.elab_forRange, hnE]
    show CZc dim (3*i'+2) sl' aenv lenv (FormalRV.QParam.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1)) (.var "k")]
            MapExpr.idM))
        (j + 2 - 2 - 0))
    rw [show j + 2 - 2 - 0 = j from by omega]
    -- ⚠ THE DISTINGUISHED TRIP MOVED.  Cell `i'` is trip `k₀ = j − i'` (unchanged), but the slot
    -- that trip writes is `cb+1+k₀`, which is `sl'` — under the OLD allocation it was `cb + i'`.
    refine cz_unrollAsc j (j - i') (by omega) ?_ (fun k hk => ?_) (fun k hk1 hk2 => ?_)
    · refine cz_gidneyMeasInteriorRev _ lenv f _ _ _ rfl i' sl' ?_ ?_ (by omega)
      · show j + 2 - 2 - (0 + (j - i')) = i'
        omega
      · show cbE.eval eenv aenv + 1 + ((0:Nat) + (j - i')) = sl'
        omega
    · refine kz_gidneyMeasInteriorRev _ lenv f _ _ _ rfl (j - k) (cb + 1 + k) ?_ ?_ (by omega)
        (by omega)
      · show j + 2 - 2 - (0 + k) = j - k
        omega
      · show cbE.eval eenv aenv + 1 + ((0:Nat) + k) = cb + 1 + k
        omega
    · refine kz_gidneyMeasInteriorRev _ lenv f _ _ _ rfl (j - k) (cb + 1 + k) ?_ ?_ (by omega)
        (by omega)
      · show j + 2 - 2 - (0 + k) = j - k
        omega
      · show cbE.eval eenv aenv + 1 + ((0:Nat) + k) = cb + 1 + k
        omega
  show CZc dim (3*i+2) sl aenv lenv
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · -- ★ CARRY `0` — released LAST, into the TOP slot `(cb+n)−1 = cb+j+1`.  It was `cb` before.
    refine cz_seq_right
      (kz_gidneyMeasLastRev eenv lenv (f+4) _ _ _ rfl (j+1) cb ?_ hcb (by omega) (by omega)) ?_
    · show nE.eval eenv aenv - 1 = j + 1
      omega
    · refine cz_seq_right (hloopKZ sl (by omega) (fun k hk => by omega)) ?_
      refine cz_gidneyMeasFirstRev eenv lenv (f+2) _ _ rfl sl ?_ (by omega)
      show cbE.eval eenv aenv + nE.eval eenv aenv - 1 = sl
      omega
  · rcases Nat.lt_or_ge i (j+1) with hlt | hge
    · -- ★ AN INTERIOR CARRY `1 ≤ i ≤ j` — released at trip `j−i`, into slot `cb+1+(j−i)`.
      refine cz_seq_right
        (kz_gidneyMeasLastRev eenv lenv (f+4) _ _ _ rfl (j+1) cb ?_ hcb (by omega) (by omega)) ?_
      · show nE.eval eenv aenv - 1 = j + 1
        omega
      · refine cz_seq_left (hloopCZ i sl hpos (by omega) hsl) ?_
        refine kz_gidneyMeasFirstRev eenv lenv (f+2) _ _ rfl (cb + j + 1) ?_ (by omega) (by omega)
        show cbE.eval eenv aenv + nE.eval eenv aenv - 1 = cb + j + 1
        omega
    · -- ★ CARRY `n−1 = j+1` — released FIRST, into the BOTTOM slot `cb`.  It was `cb+n−1` before.
      have hij : i = j + 1 := by omega
      subst hij
      refine cz_seq_left ?_ ?_
      · refine cz_gidneyMeasLastRev eenv lenv (f+4) _ _ _ rfl (j+1) sl ?_ ?_ (by omega)
        · show nE.eval eenv aenv - 1 = j + 1
          omega
        · show cbE.eval eenv aenv = sl
          omega
      · refine kz_seq (hloopKZ (3*(j+1)+2) (by omega) (fun k hk => by omega)) ?_
        refine kz_gidneyMeasFirstRev eenv lenv (f+2) _ _ rfl (cb + j + 1) ?_ (by omega) (by omega)
        show cbE.eval eenv aenv + nE.eval eenv aenv - 1 = cb + j + 1
        omega

/-! ## §7. THE WHOLE PROGRAM

## ⚠⚠★★★★★★ 2026-08-19 — **`∀ cb` IS GONE, AND KEEPING IT WOULD HAVE BEEN THE VACUITY TRAP**

This theorem used to take `(cb : Nat)` with `hcb : (GExpr.var "cb").eval eenv aenv = cb` and
`hcbn : 3*j+6 ≤ cb`.  `cb` LEFT `MeasAdderLegacy.prog`'s `params` on 2026-08-19 — a program's slot `c[j]`
IS record wire `qubits + j`, so the base it hands its callee must be its own declared width — and
`FormalRV.QParamSpec.Programs.measAdder` is now
`Circ.call "gidneyAddMeasured" [.var "n", .mul (.lit 3) (.var "n")] MapExpr.idM`
(`FormalRV.Examples.MeasAdder.Spec.measAdder_is_the_call`, a `rfl` pin, used below so this proof inherits its loud
failure).

⚠ Had `hcb` been left in place, `GExpr.eval`'s var arm returns `0` for an UNBOUND variable, so at
every environment the program is actually elaborated in it would force `cb = 0` and then `hcbn`
would read `3j+6 ≤ 0` — CONTRADICTORY.  The theorem would have stayed green, been applied nowhere,
and any *use* of it would have been vacuous.  ⇒ the base is DERIVED (`3·(j+2)`), not quantified,
and the only free datum left is the carry index `i` and its slot `sl`. -/

theorem cz_measAdderProg {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2)
    (i sl : Nat) (hi : i < j + 2) (hsl : sl + i = 3*(j+2) + j + 1) :
    CZc dim (3*i+2) sl aenv lenv
      (elabAt genv aenv (f + 19) eenv FormalRV.QParamSpec.Programs.measAdder) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := FormalRV.Examples.MeasAdder.Spec.gidneyAddMeasured_defines
  rw [FormalRV.Examples.MeasAdder.Spec.measAdder_is_the_call]
  show CZc dim (3*i+2) sl aenv lenv (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured"
      [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] MapExpr.idM))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  refine cz_seq_right
      (kz_gidneyForward eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn (by omega))
    (cz_seq_right
      (kz_finalCxCascade eenv lenv (f+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn
        (fun k hk => by omega))
      (cz_gidneyMeasReverse eenv lenv f (GExpr.var "n")
        (GExpr.mul (GExpr.lit 3) (GExpr.var "n")) MapExpr.idM rfl j (3*(j+2))
        hn ?_ (by omega) i sl hi (by omega)))
  show 3 * (GExpr.var "n").eval eenv aenv = 3*(j+2)
  rw [hn]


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
-- ⚠ these three `open`s were inserted INSIDE the doc comment above by a line-based sweep that read
--   the prose line `import Grover for it.` as an `import`; moved out 2026-09-01 (`GadgetSpec` was unknown).
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

open FormalRV.BQAlgo (carry_idx)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Examples.MeasAdder.Spec (measAdder_W measAdder_W_eq measAdder_A nOf cbOf lowerProg
  measAdder_A1_holds measAdderSpec_nineSlotsFilled measAdder_A2_gives_zero_born_probability
  measAdder_lowers_holds)

/-- **★★★★★★ `A2`, DISCHARGED — AT THE SLOT THE RELEASE OF CARRY `i` ACTUALLY WRITES.**

∀ `dim`, ∀ `env` admitted by `W`, ∀ lowering `C`, ∀ `ρ` whose RECORD SLOT `cb + (n − 1 − i)` starts
at `|0⟩` — and no other precondition on `ρ` at all — and ∀ carry `i < n`: the outcome-`1` component
of carry `i` has zero weight.

⚠⚠⚠ **THE SLOT IN THE PRECONDITION MOVED FROM `cb + i` TO `cb + (n − 1 − i)` ON 2026-08-19, AND
THAT IS A CONTENT CHANGE, NOT A RENAMING.**  `gidneyMeasReverse` allocates record slots in TIME
order now, and it releases carry `n−1` FIRST and carry `0` LAST — so the cell that releases carry
`i` writes slot `cb + n − 1 − i` (`cz_gidneyMeasReverse`, §6; `GidneyPrograms.lean:268-284`;
MEASURED at `n = 2` in §M below and at `n = 3` by the program lane).  The old statement asked for
the WRONG slot to be clean at every `i` with `2i ≠ n−1`, and a hypothesis about the wrong wire is
not a weaker hypothesis — it is a false theorem.  See the box above `measAdder_A_holds`. -/
theorem measAdder_A2_holds (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (C : BaseCom dim) (hC : lowerProg dim env = some C) :
    ∀ (ρ : DensityMat dim) (i : Nat), i < nOf env →
      proj (cbOf env + (nOf env - 1 - i)) dim false * ρ = ρ →
        proj (carry_idx i) dim true * c_eval C ρ * (proj (carry_idx i) dim true)ᴴ = 0 := by
  intro ρ i hi hrec
  -- ⚠ 2026-08-19: `measAdder_W` HAS THREE CONJUNCTS.  The `obtain` used to read
  -- `⟨hn2, hband, hsep, hcont⟩`; the separation clause left `W` (it became `3n ≤ 3n`) and is now
  -- `measAdder_recSep`.  Nothing below needs it: the base is DERIVED from the program.
  -- ⚠ 2026-08-20: THROUGH `.mp`.  `W` is now the `holds` of the `requires` line parsed out of
  -- `FormalRV/Examples/MeasAdder/MeasAdderLegacy.prog`, so a bare `obtain … := hw` states `hn2` in terms of
  -- `GExpr.eval (("dim", dim) :: env) …` — defeq to `nOf env`, but `omega` matches SYNTACTICALLY.
  obtain ⟨hn2, -, -⟩ := (measAdder_W_eq dim env).mp hw
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  have hcb : cbOf env = 3 * (j + 2) := by rw [FormalRV.Examples.MeasAdder.Spec.cbOf_eq, hj]
  have hcz : CZc dim (3*i+2) (cbOf env + (nOf env - 1 - i)) [] env
      (elabAt genv [] (5 + 19) env FormalRV.QParamSpec.Programs.measAdder) :=
    cz_measAdderProg (dim := dim) (aenv := []) env env 5 j hj i _ (by omega) (by omega)
  exact a2_of_zeroAt dim (carry_idx i) _ (hcz C hC ρ hrec)

/-- ★ **THE POSITION-BLIND COROLLARY** — and the form a caller should want.  If `ρ` is clean on the
WHOLE record band `[cb, cb+n)` then EVERY carry comes back to `|0⟩`, and the statement no longer
mentions which release writes which slot.  It is what `Encodes`' sixth clause supplies verbatim
(`FormalRV.Examples.MeasAdder.Spec.Encodes`, clause 6 is exactly `∀ i < n, f (cbOf env + i) = false`), so it is the clause
that survives ANY future re-allocation of the record. -/
theorem measAdder_A2_holds_band (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (C : BaseCom dim) (hC : lowerProg dim env = some C) (ρ : DensityMat dim)
    (hρ : ∀ k, k < nOf env → proj (cbOf env + k) dim false * ρ = ρ)
    (i : Nat) (hi : i < nOf env) :
    proj (carry_idx i) dim true * c_eval C ρ * (proj (carry_idx i) dim true)ᴴ = 0 := by
  refine measAdder_A2_holds dim env hw C hC ρ i hi (hρ (nOf env - 1 - i) ?_)
  obtain ⟨hn2, -, -⟩ := (measAdder_W_eq dim env).mp hw
  omega

/-! ### ✅★★★★★★ §8a. **THE WITHDRAWAL IS LIFTED, 2026-08-20 — THE ONE-TOKEN UPSTREAM FIX LANDED.**

Everything below the next rule was written to DIAGNOSE a false spec clause, and the diagnosis was
right.  `FormalRV/QParamSpec/MeasAdder.lean`'s `measAdder_A` now conditions `A2` on
`proj (cbOf env + (nOf env − 1 − i))` — option **(a)**, the STRONGER of the two repairs this section
offered — so `measAdder_A2_holds` discharges it verbatim and `measAdder_A1_holds` is unaffected, as
predicted.  `measAdder_A_holds` and `measAdderSpecProved` are RESTORED at the end of this section,
unchanged from the forms named below.

⚠ **THE DIAGNOSIS IS KEPT VERBATIM**, because the refuting configuration is the durable content:
it is what makes the new index a measured fact rather than a preference, and
`measAdder_A2_slot_map_is_not_the_identity` (§9, CONTROL 4) is its compiled residue.

────────────────────────────────────────────────────────────────────────────────────────────────

### ⚠⚠⚠ THE DIAGNOSIS, AS WRITTEN ON 2026-08-19 — **`measAdder_A`'s
`A2` CLAUSE IS NOW FALSE, AND I COULD NOT REPAIR IT FROM THIS FILE.**

`MeasAdder.lean:749-751` states `A2` as

  `∀ (ρ : DensityMat dim) (i : Nat), i < nOf env →`
  `  proj (cbOf env + i) dim false * ρ = ρ →`
  `    proj (carry_idx i) dim true * c_eval C ρ * (proj (carry_idx i) dim true)ᴴ = 0`

— the record slot is indexed BY THE CARRY INDEX `i`, in the same clause.  That was correct while
every release cell computed its own slot as `cb + i`.  Since 2026-08-19 the cell that releases carry
`i` writes slot `cb + (n − 1 − i)` (§6, and `MeasAdderStructure.gidneyMeasReverse_defines`' own
note), so the clause conditions the conclusion on a slot the release of carry `i` NEVER TOUCHES.

**IT IS FALSE, NOT MERELY UNPROVED, AND HERE IS THE CONFIGURATION.**  Take `n = 2`, `dim = 8`
(`measAdder_W_inhabited`), `cb = cbOf = 6`, `i = 0`.  Carry `0` is released LAST, by
`gidneyMeasFirstRev`, into slot `cb + n − 1 = 7`.  Let `ρ` be the basis state whose slot `6` reads
`0` and whose slot `7` reads `1`.  The hypothesis `proj (6 + 0) dim false * ρ = ρ` HOLDS.  But on a
dirty slot the release inverts: the outcome-`1` branch XORs the slot back to `0` so the `cif` guard
reads `false` and the reset never fires, and the outcome-`0` branch leaves the slot at `1` so the
guard fires and `X` DRIVES the carry to `|1⟩` — the carry ends at `|1⟩` in ALL of the weight
(`zeroAt_release_into`'s docstring; `MeasAdderState.mxInto_chan_mixture`'s `hf` is the same
hypothesis).  ⇒ the conclusion fails at `i = 0`.  The same argument refutes every `i` with
`2i ≠ n − 1`.

⇒ `measAdder_A dim env` is UNINHABITED at every `W`-admitted point, so
`measAdderSpec_nineSlotsFilled` cannot be applied and `measAdderSpecProved : GadgetSpec` — the
"MeasAdder is 10/10" claim — **is withdrawn**.  ⚠ It is not deleted quietly and it is not replaced
by a weaker record: `measAdder_A2_holds` above is the TRUE theorem at full channel strength, and it
is strictly stronger than the false clause in every direction except the index it is stated at.

**THE FIX IS ONE TOKEN AND IT IS NOT IN THIS FILE.**  In `MeasAdder.lean`'s `measAdder_A`, replace
`proj (cbOf env + i)` by either
  (a) `proj (cbOf env + (nOf env - 1 - i))`  — strongest, and it makes `A2` the one clause in the
      spec that PINS the slot allocation, which the root's own note says nothing in §1–§6 does; or
  (b) `(∀ k, k < nOf env → proj (cbOf env + k) dim false * ρ = ρ)` — position-blind, matching the
      root's stated intent that every record-facing clause be a `∀` over the band.
`measAdder_A2_holds` discharges (a) verbatim and `measAdder_A2_holds_band` discharges (b) verbatim;
`measAdder_A1_holds` is unaffected either way (`bandMix` is peel-order-blind at every width,
`bandMix_succ_low`).
The moment either lands, `measAdder_A_holds` is
`fun dim env hw C hC => ⟨measAdder_A1_holds dim env hw C hC, measAdder_A2_holds dim env hw C hC⟩`
and `measAdderSpecProved` comes back unchanged.  ⚠ Reported upstream rather than reached across:
`MeasAdder.lean` is another lane's file.

✅ **(a) LANDED, 2026-08-20.**  The prediction above is discharged LITERALLY — the term below is the
one this paragraph names, character for character, and it typechecks only because `A2`'s new index
is exactly `measAdder_A2_holds`'s. -/

/-! ### ★★★★★★ §8b. `measAdder_A`, DISCHARGED — BOTH CONJUNCTS, AT EVERY `W`-ADMITTED POINT -/

/-- **★★★★★★ `A`, DISCHARGED.**  `A1` (per-branch, `MeasAdderClassical`) and `A2` (the
    outcome-averaged channel, §8) in one term.  ⚠ Neither half implies the other and neither is
    weakened here: this is the record's own `measAdder_A`, unedited, taken as the goal. -/
theorem measAdder_A_holds :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env :=
  fun dim env hw C hC =>
    ⟨measAdder_A1_holds dim env hw C hC, measAdder_A2_holds dim env hw C hC⟩

/-- ★★★★★★★ **THE DELIVERABLE — `FormalRV/QParamSpec/SPECS.md` §3 AS AN INHABITED `GadgetSpec`.**
    A `def` with ZERO arguments: every W/S/A/R/N field is a discharged theorem, and if any one of
    the ten were a weakened restatement this would be a TYPE ERROR.
    ⚠ WITHDRAWN 2026-08-19 (§8a) and restored here — not re-derived: the withdrawal was a false
    clause upstream, and the repair is the one §8a prescribed. -/
noncomputable def measAdderSpecProved : GadgetSpec :=
  measAdderSpec_nineSlotsFilled measAdder_A_holds

/-- ★ …and the inhabited record carries THE program, THE gadget library and THE fuel. -/
theorem measAdderSpecProved_pins :
    measAdderSpecProved.prog = FormalRV.QParamSpec.Programs.measAdder
      ∧ measAdderSpecProved.genv = FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets
      ∧ measAdderSpecProved.fuel [] = 24 :=
  FormalRV.Examples.MeasAdder.Spec.measAdderSpec_nineSlotsFilled_prog measAdder_A_holds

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

/-- ★ CONTROL 2.  `A2`'s precondition is SATISFIABLE, and by the canonical input: the encoder
`adder_input_F n a b` is `false` at every wire `≥ 3n`, and `measAdder_recSep` puts the whole record
band there.  ⇒ the hypothesis does not empty the claim.

⚠⚠ **TWO THINGS MOVED HERE ON 2026-08-19, AND BOTH MAKE IT STRONGER.**
* The SLOT is now `cbOf env + (nOf env − 1 − i)`, tracking `measAdder_A2_holds`.  Stating the
  control at the OLD slot would have left a green control guarding a clause nothing uses.
* The `hd : cbOf env + i < dim` HYPOTHESIS IS GONE — it is DERIVED from `W`'s containment clause
  (`cbOf env + nOf env ≤ dim`) and `hi`.  That is what makes `hw` load-bearing here: the old proof
  used `hw.2.2.1` for the band bound, which is the conjunct `W` LOST, and after the arity change
  `hw` would otherwise have been an unused hypothesis — the "clause never instantiated" shape this
  file is supposed to catch, not commit. -/
theorem measAdder_A2_precondition_holds_at_the_encoder (dim : Nat) (env : VarEnv)
    (hw : measAdder_W dim env) (a b i : Nat) (hi : i < nOf env) :
    proj (cbOf env + (nOf env - 1 - i)) dim false
        * FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
            (FormalRV.BQAlgo.adder_input_F (nOf env) a b) =
      FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
        (FormalRV.BQAlgo.adder_input_F (nOf env) a b) := by
  obtain ⟨hn2, -, hcont⟩ := (measAdder_W_eq dim env).mp hw
  refine FormalRV.QParamSpec.BasisZeroAt.zeroAt_pureOf dim (cbOf env + (nOf env - 1 - i)) _ (by omega) ?_
  exact FormalRV.Examples.MeasAdder.Spec.adder_input_F_above_band (nOf env) a b _
    (by have := FormalRV.Examples.MeasAdder.Spec.measAdder_recSep env; omega)

/-- ★ CONTROL 3.  `A2` has the physical reading it claims, at EVERY carry and EVERY record-clean
input state: the Born probability of reading `1` on carry `i` is exactly `0`
(`CircBornRail.outcomeProb`, the repo's own definition).  ⚠ Re-pointed at the slot the release of
carry `i` writes, with `measAdder_A2_holds`. -/
theorem measAdder_A2_zero_born_at_every_carry (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (C : BaseCom dim) (hC : lowerProg dim env = some C) (ρ : DensityMat dim) (i : Nat)
    (hi : i < nOf env) (hrec : proj (cbOf env + (nOf env - 1 - i)) dim false * ρ = ρ) :
    outcomeProb dim (c_eval C ρ) (carry_idx i) true = 0 :=
  measAdder_A2_gives_zero_born_probability (carry_idx i) (c_eval C ρ)
    (measAdder_A2_holds dim env hw C hC ρ i hi hrec)

/-- ★ CONTROL 4 — **NEW, AND IT IS WHAT KEEPS §8a's REFUTATION FROM BEING A MATTER OF OPINION.**
The two slot maps DISAGREE somewhere `W` admits: at `n = 2` the release of carry `0` writes slot
`cbOf + 1`, not `cbOf + 0`.  Stated as arithmetic on the two index functions so that it is a claim
a reader can check against `Circ.measSlots` without reading a proof: if the old `A2` and the new one
agreed, this would be unprovable. -/
theorem measAdder_A2_slot_map_is_not_the_identity :
    ∃ n i : Nat, 2 ≤ n ∧ i < n ∧ n - 1 - i ≠ i :=
  ⟨2, 0, by omega, by omega, by omega⟩


/-! ## §V. THE VERIFIER GATE -/

#print axioms zeroAt_meas_fix_X
#print axioms zeroAt_X_of_oneAt
#print axioms zeroAt_release_cell
#print axioms zeroAt_mzInto_cell
#print axioms zeroAt_release_into
#print axioms kz_gidneyForward
#print axioms kz_finalCxCascade
#print axioms cz_release_cell
#print axioms cz_gidneyMeasReverse
#print axioms cz_measAdderProg
#print axioms measAdder_A2_holds
#print axioms measAdder_A2_holds_band

end FormalRV.Examples.MeasAdder.Ancilla

#verify_clean FormalRV.Examples.MeasAdder.Ancilla.zeroAt_meas_fix_X
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.zeroAt_release_cell
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.zeroAt_mzInto_cell
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.ez_mzInto
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.projAt_conj_proj
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.projAt_kill
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.proj_X_swap
-- ★★★★★★ the two-wire release: the carry is cleared, and it needs the record contract
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.zeroAt_release_into
-- ★ the FORWARD sweep at a foreign wire — new, and the price of the record
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.kz_gidneyFirst
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.kz_gidneyInterior
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.kz_gidneyLast
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.kz_gidneyForwardProp
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.kz_gidneyForward
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.kz_finalCxCascade
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.kz_gidneyMeasLastRev
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.oneAt_maFix
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.a2_of_zeroAt
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.cz_release_cell
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.kz_release_cell
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.cz_unrollAsc
-- ★★ the slot map, at the gadget that decides it and at the whole program
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.cz_gidneyMeasInteriorRev
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.cz_gidneyMeasFirstRev
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.cz_gidneyMeasReverse
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.cz_measAdderProg
-- ★★★★★★ the deliverables.  ⚠ `measAdder_A_holds`, `measAdderSpecProved` and
-- `measAdderSpecProved_pins` were WITHDRAWN on 2026-08-19 — `measAdder_A`'s `A2` clause was false
-- at the shipped slot allocation — and are RESTORED here, unchanged, by the one-token upstream
-- repair §8a prescribed and §8b applies.
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.measAdder_A2_holds
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.measAdder_A2_holds_band
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.measAdder_A_holds
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.measAdderSpecProved
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.measAdderSpecProved_pins
-- ★ anti-vacuity
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.measAdder_A_premise_is_satisfiable
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.measAdder_A2_precondition_holds_at_the_encoder
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.measAdder_A2_zero_born_at_every_carry
#verify_clean FormalRV.Examples.MeasAdder.Ancilla.measAdder_A2_slot_map_is_not_the_identity
