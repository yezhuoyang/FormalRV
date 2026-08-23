/-
  FormalRV.QParamSpec.MeasAdderState — ★★★★★★ **THE QUANTUM HALF OF `hS` IS CLOSED (2026-08-18).**
  ══════════════════════════════════════════════════════════════════════════════════════════════
  ★★★ **READ THIS BOX FIRST.  EVERYTHING BELOW IT IS THE RECORD OF HOW IT GOT HERE.**

  The 2026-08-17 header (kept verbatim from "⚠⚠⚠ THE QUANTUM HALF…" down) said `hS` was REFUTED and
  left `measAdder_lowering_channel_mixture` and `measAdder_hS_open` as OPEN `def … : Prop`s.  Both
  are gone: the first is now a THEOREM and the second is subsumed by
  `measAdder_hS_of_classical` (§S6c), because the two things it was waiting for landed.

  1. **`measAdder_S` WAS RESTATED UPSTREAM.**  Its first conjunct is `bandMix dim cb n g`, the
     uniform mixture over the record band with ONE qubit content — not `pureOf dim g`.  §X4's
     refutation is untouched; what changed is that the spec no longer asks for the false thing.
  2. **`measAdder_W` GREW `3n ≤ cb` AND `cb + n ≤ dim`.**  §S6a asked for exactly these two and
     recorded that `W` supplied neither.  It supplies both now, which is what makes the
     composition below unconditional at every `W`-admitted point.

  ★★ WHAT IS NEW HERE, ALL OF IT PROVED: §M's mixture ledger `MxL`, the frame predicate `Frames`
  and the fact that every bit function of §S3 satisfies it below `3n`, the per-cell entries for the
  three reverse-sweep gadgets, the descending interior loop, and
  `MxL_measAdderProg` — the whole elaborate's density channel in closed form, at every width.
  ⇒ `measAdder_lowering_channel_mixture` and `measAdder_hS_of_classical`.

  ⚠ `StL_release` IS STILL REFUTED and `StL` still cannot carry the reverse sweep; §M does not
  resurrect it, it replaces the CARRIER.  `StL` survives for the measurement-free prefix, which is
  exactly what `MxL_pure_seq` consumes.
  ══════════════════════════════════════════════════════════════════════════════════════════════
  ⚠⚠⚠ **THE 2026-08-17 HEADER, KEPT AS THE RECORD: "THE QUANTUM HALF OF `hS` IS *NOT* CLOSED".**
  THE HEADER THIS FILE USED TO CARRY IS KEPT VERBATIM BELOW, AND EVERY LINE OF IT IS NOW WRONG.
  It said: "`measAdder_hS_of_classical` reduces `hS` … to `measAdder_classical_S`, a statement about
  a BIT FUNCTION … Everything quantum is discharged here", with four layers `L0`–`L3`, of which `L2`
  read "`StL_release` — the `n` X-basis releases.  Each one maps `|f⟩⟨f|` to `|f[carry := 0]⟩⟨…|`
  UNCONDITIONALLY: the two measurement outcomes carry the SAME basis label, so the mixture is pure."

  ★★★★★★ **WHAT CHANGED, AND WHY THE OLD `L2` WAS TRUE THEN AND IS FALSE NOW.**
  `GateLangLower` used to DISCARD `Circ.measure`'s record index, so `GidneyPrograms.measANDNRelease`
  had to alias the record to the carry: `measure c c ⨾ cif c (fixup ⨾ X c)`.  The reset then cleared
  the RECORD as well as the qubit, the two outcome branches ended on the SAME basis label, and the
  channel really was `pureOf → pureOf`.  The lowering honours the index now and the cell is
  `measANDNRelease r t c s` with `s = cb + i` (`GidneyPrograms.lean:145/241-268`).  ⇒

    · `H c` puts the carry in an equal superposition, so the outcome is genuinely 50/50;
    · the outcome is written to slot `s`, which NO later gate clears;
    · both branches end with `c = 0` — and with DIFFERENT bits on `s`.

  The output is the two-term mixture `½·|f[c:=0][s:=1]⟩⟨…| + ½·|f[c:=0]⟩⟨…|`.  §X3 COMPUTES it and
  §X4 PROVES no `pureOf` equals it.  ⇒ `StL_release` is refuted (`StL_release_refuted`), and with it
  every theorem that was built on it: `StL_gidneyMeasLastRev`, `StL_gidneyMeasInteriorRev`,
  `StL_gidneyMeasFirstRev`, `StL_gidneyMeasReverse`, `StL_measAdderProg`,
  `measAdder_lowering_channel` and `measAdder_hS_of_classical`.  None of them is weakened; each is
  REMOVED with the refutation recorded in its place (§S2b / §S4b / §S5b / §S6).

  ★★★ **AND `measAdder_S` ITSELF IS NOW UNSATISFIABLE — REPORTED UPSTREAM.**  `measAdder_S`
  (`FormalRV/QParamSpec/MeasAdder.lean:366`) demands `c_eval C (pureOf dim f) = pureOf dim g`, a PURE
  output; `measAdder_A`'s `A1` demands the same.  §X4 says one release destroys purity, so `hS`
  cannot be discharged for the shipped statement at any `n ≥ 1`.  It is written down here, unproved
  and named, as `measAdder_hS_open`, together with the shape that IS believed true —
  `measAdder_lowering_channel_mixture`, whose output is `bandMix dim cb n (vAll j f)`, the uniform
  mixture over the record band with the SAME qubit content `vAll j f`.

  ★★★ **TWO HYPOTHESES `measAdder_W` DOES NOT SUPPLY, AND ONE OF THEM IS CONTRADICTED BY `S`.**
  `measAdder_W dim env = 2 ≤ n ∧ 3n ≤ dim` says nothing about `cb`.  §X3 needs
  (1) `cb + i` in range and distinct from `3i+2`, and (2) the `|0⟩`-record contract `f (cb+i) = false`
  — LOAD-BEARING: with the slot already set the write XORs back to `0`, the guard reads `false`, and
  the reset NEVER FIRES.  MEASURED on the shipped object (`Circ.measSlots` on `elabProg`):
  `n = 2, cb = 0 → slots [0,1]`; `n = 3, cb = 0 → slots [0,1,2]`; `n = 3, cb = 37 → [37,38,39]`,
  against `Circ.qubitWires = [0..3n)`.  At the record's own `env2`/`E n` (`cb = 0`) the record band
  sits ON the data band — slot `0` IS `read_idx 0`, slot `1` IS `target_idx 0`, slot `2` IS
  `carry_idx 0` — and `Encodes` PINS those wires to the operands.  Both facts are PROVED here:
  `measAdder_record_band_collides_at_env2` and `measAdder_Encodes_forces_dirty_record`.

  ★★ WHAT SURVIVES, PROVED AND GATED.
    §X1  `mxRzCell_channel_pureOf_gen` — the ALIASED cell (`measure q q`) still has a pure channel,
         and this version is STRICTLY STRONGER than the shipped `CircMzFragment` one: `dPhase P` and
         `pSafe` are gone, because at `off = 0` the reset clears the record and the fixup never runs.
    §X2  `maFix_fixes_smul_pureOf` — MeasAdder's `X t ; CZ r t ; X t` fixup is inert on a scalar
         multiple of a basis state.  Still load-bearing: in the NEW cell the fixup DOES run, in the
         branch that measured `1`, and this is what discharges it.
    §X3  `mxInto_chan_mixture` / `release_channel` — the shipped release cell's channel, exactly.
    §X4  `mxInto_output_not_pureOf` — no `pureOf` equals it.
    §S1–§S4  the pure ledger `StL` and the measurement-free gadgets, unchanged.
    §S5b `StL_measAdder_prefix` — `gidneyForward ⨾ finalCxCascade`, the whole measurement-free
         prefix of the program, still lands on `vCas (j+2) (vLast (j+1) (vFwd j f))`.
    §S7  the handoff to `FormalRV.BQAlgo`'s proved chain — untouched, it is about BIT FUNCTIONS.

  ⚠ DOWNSTREAM, STATED SO IT IS NOT DISCOVERED THE HARD WAY: `FormalRV/QParamSpec/MeasAdderClassical.lean`
  applies `measAdder_hS_of_classical` and `measAdder_lowering_channel`, and
  `FormalRV/QParamSpec/MeasAdderAncilla.lean` applies `StL_measAdderProg`.  Both must follow this file.
  `measAdder_classical_S` is DELIBERATELY unchanged so that `MeasAdderClassical`'s closed proof of it
  survives verbatim — it is the qubit half of the mixture.

  ─────────────────────────────────────────────────────────────────────────────────────────────
  THE SUPERSEDED HEADER, KEPT AS THE RECORD OF WHAT WAS CLAIMED (⚠ `L0`–`L3` ARE ALL RETIRED):

    L0  the lowering        `StL_measAdderProg` — `elabProg` lowers, ∀ `n ≥ 2`, ∀ `dim ≥ 3n`, by the
                            SAME `unrollAsc` peeling `MeasAdderSpace` §W3 uses for `Circ.wires`.
    L1  the straight line   `StL_CX` / `StL_CCX` — `c_eval_embedU_pureOf` + the Core basis-action
                            lemmas.  ★ THIS ONE IS STILL TRUE AND STILL HERE.
    L2  the measured rail   `StL_release` — REFUTED, see above.
    L3  the read-off        `measAdder_lowering_channel` — REFUTED, see above.

  ★★ THE FIXUP IS PAPER-FAITHFUL, AND THAT IS NOT OBVIOUS.  `X t ; CZ r t ; X t` is a NEGATED-input
  CZ — phase `(−1)^{read ∧ ¬target}`, NOT Gidney's textbook `(−1)^{read ∧ target}`.  It is the
  right one here: `FormalRV/Shor/MeasuredAdderCarryPhys.lean`'s header records that in the
  POST-FINAL-CX ordering the measured carry holds `read_i ∧ ¬target_i` at fire time
  (counterexample to the plain form: `a=1, b=0, c=0`).  ⚠ Nothing on the `pureOf` DIAGONAL depends
  on WHICH diagonal it is, so this note is provenance, not a load-bearing step.

  ⚠ WHAT REMAINS ON THE CLASSICAL SIDE, EXACTLY (UNCHANGED).  `measAdder_classical_S j`: that the
  composite bit function `vAll j` — which §S3 gives in closed form, one clause per wire list of
  `MeasAdderSpace` §W1 — satisfies the three value clauses.  `vAll` differs from
  `FormalRV.BQAlgo`'s PROVED chain (`Gidney.post_full_reverse_invariant_holds`) in exactly `n`
  places: each uncompute `CCX(read i, target i, carry i)` is replaced by `carry i := false`.
-/
import FormalRV.QParamSpec.MeasAdderSpace
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment
import FormalRV.Arithmetic.RippleCarryAdder.RippleCarryAdderPostStates
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000

-- ⚠ A `theorem SENTINEL : (1:Nat) = 2 := rfl` sat here for every verification run of this
-- file and ERRORED every time; it is removed only so the shipped file is EXIT=0.

namespace FormalRV.QParamSpec.MeasAdder

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.Programs (measAdder)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf c_eval_embedU_pureOf)
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge
open scoped Matrix

/-! ## §X1. THE X-BASIS RELEASE AT AN ABSTRACT FIXUP -/

theorem mxRzCell_channel_pureOf_gen (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q : GExpr) (P : Circ)
    (hq : q.eval env aenv < dim)
    (Pc : BaseCom dim) (hPc : P.toBaseCom aenv dim env 0 = some Pc) :
    ∃ C : BaseCom dim, (mxRzCell q P).toBaseCom aenv dim env 0 = some C
        ∧ ∀ f : Nat → Bool,
            c_eval C (pureOf dim f) = pureOf dim (update f (q.eval env aenv) false) := by
  have hlow : (mxRzCell q P).toBaseCom aenv dim env 0
      = some (Com.useq (Com.embedU (BaseUCom.H (0 + q.eval env aenv)))
          (Com.useq (Com.meas (0 + q.eval env aenv)
              (Com.embedU (BaseUCom.X (q.eval env aenv))) Com.cskip)
            (Com.meas (q.eval env aenv)
              (Com.useq Pc (Com.embedU (BaseUCom.X (0 + q.eval env aenv)))) Com.cskip))) := by
    simp only [mxRzCell, Circ.toBaseCom, hPc]
  rw [Nat.zero_add] at hlow
  refine ⟨_, hlow, fun f => ?_⟩
  show c_eval (Com.meas (q.eval env aenv)
      (Com.useq Pc (Com.embedU (BaseUCom.X (q.eval env aenv)))) Com.cskip)
      (c_eval (resetCell dim (q.eval env aenv))
        (c_eval (Com.embedU (BaseUCom.H (q.eval env aenv) : BaseUCom dim)) (pureOf dim f))) = _
  rw [resetCell_after_H_pureOf dim (q.eval env aenv) hq f,
    c_eval_meas_pureOf dim (q.eval env aenv) hq _ Com.cskip (update f (q.eval env aenv) false),
    if_neg (by rw [update_eq]; simp)]
  rfl

/-! ## §X2. MEASADDER'S FIXUP IS INERT ON THE `pureOf` COLUMN -/

theorem update_self (f : Nat → Bool) (n : Nat) : update f n (f n) = f := by
  funext i
  by_cases h : i = n
  · subst h; rw [update_eq]
  · rw [update_neq _ _ _ _ h]

def maFix (r t : GExpr) : Circ :=
  Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (GExpr.lit 0)) ⨾ Circ.X t)

theorem maFix_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (r t : GExpr) :
    (maFix r t).toBaseCom aenv dim env off
      = some (Com.useq (Com.embedU (BaseUCom.X (off + t.eval env aenv)))
          (Com.useq
            (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
              (off + r.eval env aenv) (off + t.eval env aenv)
              (-(Real.pi / (2 : ℝ) ^ ((GExpr.lit 0).eval env aenv)))))
            (Com.embedU (BaseUCom.X (off + t.eval env aenv))))) := rfl

theorem maFix_fixes_smul_pureOf (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (r t : GExpr) (hr : off + r.eval env aenv < dim) (ht : off + t.eval env aenv < dim)
    (hrt : r.eval env aenv ≠ t.eval env aenv)
    (Pc : BaseCom dim) (hPc : (maFix r t).toBaseCom aenv dim env off = some Pc)
    (z : ℂ) (g : Nat → Bool) :
    c_eval Pc (z • pureOf dim g) = z • pureOf dim g := by
  rw [maFix_toBaseCom dim aenv env off r t] at hPc
  rw [← Option.some.inj hPc, c_eval_smul]
  congr 1
  show c_eval (Com.embedU (BaseUCom.X (off + t.eval env aenv)))
      (c_eval (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
          (off + r.eval env aenv) (off + t.eval env aenv)
          (-(Real.pi / (2 : ℝ) ^ ((GExpr.lit 0).eval env aenv)))))
        (c_eval (Com.embedU (BaseUCom.X (off + t.eval env aenv))) (pureOf dim g))) = _
  rw [c_eval_embedU_pureOf dim _ g (update g (off + t.eval env aenv)
        (!g (off + t.eval env aenv)))
      (f_to_vec_X_uc_eval dim _ ht g),
    cphase_channel_pureOf dim _ _ hr ht (by omega) _ _,
    c_eval_embedU_pureOf dim _ (update g (off + t.eval env aenv) (!g (off + t.eval env aenv)))
      (update (update g (off + t.eval env aenv) (!g (off + t.eval env aenv)))
        (off + t.eval env aenv)
        (!(update g (off + t.eval env aenv) (!g (off + t.eval env aenv)))
          (off + t.eval env aenv)))
      (f_to_vec_X_uc_eval dim _ ht _)]
  rw [update_eq, update_idem, Bool.not_not, update_self]

/-! ## §X3. ★★★★★★ THE SHIPPED RELEASE CELL, AT A **REAL** RECORD SLOT — AND IT IS A MIXTURE

`GidneyPrograms.measANDNRelease` gained a fourth argument on 2026-08-17 and now reads

    H c ⨾ measure c s ⨾ cif s ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)          `GidneyPrograms.lean:145`

with `s = cb + i` a genuine record slot, no longer aliased to `c`.  `GateLangLower` honours the
index, so at `off = 0` the cell lowers to

    embedU (H c) ⨾ meas c (embedU (X s)) cskip ⨾ meas s (fixup ⨾ embedU (X c)) cskip.

★★ **THE CHANNEL IS COMPUTED BELOW AND IT IS NOT `pureOf`-VALUED.**  `H` puts wire `c` in an equal
superposition, so the measurement outcome is genuinely 50/50; the outcome is written to `s`, and the
`cif` clears `c` in the branch that read `1`.  Both branches therefore end with `c = 0` — but with
DIFFERENT bits on `s`.  ⇒ the output is the honest two-term mixture

    ½·|f[c:=0][s:=1]⟩⟨…| + ½·|f[c:=0]⟩⟨…|

and `§X4` proves that no `pureOf` equals it.  This is the same phenomenon the `CircMzFragment`
header records at `off ≠ 0` (its note 2): once the recorded wire and the measured wire are
DIFFERENT, a `pureOf → pureOf` statement of an X-basis release is FALSE, not merely unproved.
⚠ Under the OLD aliased cell the reset cleared the record too, both branches coincided, and the
channel WAS pure — which is exactly why `StL_release` used to typecheck.

★ **`f s = false` IS LOAD-BEARING AND IS NOW A HYPOTHESIS.**  A record write is `s := s XOR outcome`
(`GateLangLower.lean`, `.measure` arm).  On a state with `s` already set the two cancel: the guard
reads `false` on the branch that measured `1`, the reset never fires, and the cell leaves the carry
at `1` in half the weight.  Same hypothesis DJ's `recCell_minusAt` and Grover's `gN_recCell_pure`
acquired for the same reason.

★ `q ≠ s` is load-bearing too — at `q = s` the cell degenerates to the OLD aliased `mxRzCell`, whose
channel §X1 shows IS pure.  So the two statements do not overlap and neither subsumes the other. -/

/-- The X-basis release cell measured into a SEPARATE record slot: `Circ.mzInto`'s shape with a
classical fixup `P` in front of the reset.  ⚠ `mxRzCell q P` is the `sE := q` special case and has a
DIFFERENT channel (§X1). -/
def mxIntoCell (q sE : GExpr) (P : Circ) : Circ :=
  Circ.H q ⨾ (Circ.measure q sE ⨾ Circ.cif sE (P ⨾ Circ.X q))

theorem mxIntoCell_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q sE : GExpr) (P : Circ)
    (Pc : BaseCom dim) (hPc : P.toBaseCom aenv dim env 0 = some Pc) :
    (mxIntoCell q sE P).toBaseCom aenv dim env 0
      = some (Com.useq (Com.embedU (BaseUCom.H (0 + q.eval env aenv)))
          (Com.useq (Com.meas (0 + q.eval env aenv)
              (Com.embedU (BaseUCom.X (sE.eval env aenv))) Com.cskip)
            (Com.meas (sE.eval env aenv)
              (Com.useq Pc (Com.embedU (BaseUCom.X (0 + q.eval env aenv)))) Com.cskip))) := by
  simp only [mxIntoCell, Circ.toBaseCom, hPc]

/-- **★★★★★★ THE RELEASE CELL'S DENSITY CHANNEL, EXACTLY — A TWO-TERM MIXTURE.**  Stated on the
lowered term, so nothing about `Circ` is assumed; `mxIntoCell_channel_mixture` puts it back on the
program.  `hPfix` is the only thing asked of the fixup: that it fixes a scalar multiple of a basis
state (§X2 discharges it for MeasAdder's `X t ; CZ r t ; X t`). -/
theorem mxInto_chan_mixture (dim j s : Nat) (hj : j < dim) (hs : s < dim) (hjs : j ≠ s)
    (Pc : BaseCom dim)
    (hPfix : ∀ (z : ℂ) (g : Nat → Bool), c_eval Pc (z • pureOf dim g) = z • pureOf dim g)
    (f : Nat → Bool) (hf : f s = false) :
    c_eval (Com.useq (Com.embedU (BaseUCom.H j))
        (Com.useq (Com.meas j (Com.embedU (BaseUCom.X s)) Com.cskip)
          (Com.meas s (Com.useq Pc (Com.embedU (BaseUCom.X j))) Com.cskip)) : BaseCom dim)
      (pureOf dim f)
      = ((1 : ℂ) / 2) • pureOf dim (update (update f j false) s true)
        + ((1 : ℂ) / 2) • pureOf dim (update f j false) := by
  have hsj : s ≠ j := Ne.symm hjs
  set v0 := f_to_vec dim (update f j false) with hv0
  set v1 := f_to_vec dim (update f j true) with hv1
  set w1 := f_to_vec dim (update (update f j true) s true) with hw1
  set a : ℂ := (Real.sqrt 2 / 2 : ℂ) with ha
  set b : ℂ := (if f j then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ) with hb
  have haa : a * star a = 1 / 2 := FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
  have hneg : ∀ z : ℂ, z * star z = 1 / 2 → ((-1 : ℂ) * z) * star ((-1 : ℂ) * z) = 1 / 2 := by
    intro z hz
    rw [star_mul', star_neg, star_one]
    calc ((-1 : ℂ) * z) * ((-1 : ℂ) * star z)
        = (z * star z) * ((-1 : ℂ) * (-1 : ℂ)) := by ring
      _ = 1 / 2 := by rw [hz]; ring
  have hbb : b * star b = 1 / 2 := by
    rw [hb]
    by_cases h : f j
    · rw [if_pos h]
      exact hneg _ FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
    · simp only [Bool.not_eq_true] at h
      rw [h]
      simp only [Bool.false_eq_true, if_false, one_mul]
      exact FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
  -- projector actions at the MEASURED wire `j`
  have hp0v0 : BaseUCom.proj j dim false * v0 = v0 :=
    f_to_vec_proj_eq dim j hj false _ (update_eq f j false)
  have hp0v1 : BaseUCom.proj j dim false * v1 = 0 :=
    f_to_vec_proj_neq dim j hj false _ (by rw [update_eq]; simp)
  have hp1v0 : BaseUCom.proj j dim true * v0 = 0 :=
    f_to_vec_proj_neq dim j hj true _ (by rw [update_eq]; simp)
  have hp1v1 : BaseUCom.proj j dim true * v1 = v1 :=
    f_to_vec_proj_eq dim j hj true _ (update_eq f j true)
  -- projector actions at the RECORD slot `s` — this is where `hf` is consumed
  have hq1w1 : BaseUCom.proj s dim true * w1 = w1 :=
    f_to_vec_proj_eq dim s hs true _ (update_eq _ s true)
  have hq0w1 : BaseUCom.proj s dim false * w1 = 0 :=
    f_to_vec_proj_neq dim s hs false _ (by rw [update_eq]; simp)
  have hv0s : (update f j false) s = false := by rw [update_neq f j s false hsj, hf]
  have hq1v0 : BaseUCom.proj s dim true * v0 = 0 :=
    f_to_vec_proj_neq dim s hs true _ (by rw [hv0s]; simp)
  have hq0v0 : BaseUCom.proj s dim false * v0 = v0 :=
    f_to_vec_proj_eq dim s hs false _ hv0s
  have hXv1 : uc_eval (BaseUCom.X s : BaseUCom dim) * v1 = w1 := by
    rw [hv1, f_to_vec_X_uc_eval dim s hs (update f j true), hw1]
    congr 2
    rw [update_neq f j s true hsj, hf]
    rfl
  have hHv : uc_eval (BaseUCom.H j : BaseUCom dim) * f_to_vec dim f = a • v0 + b • v1 :=
    f_to_vec_H_uc_eval dim j hj f
  show c_eval (Com.meas s (Com.useq Pc (Com.embedU (BaseUCom.X j))) Com.cskip)
      (c_eval (Com.meas j (Com.embedU (BaseUCom.X s)) Com.cskip)
        (c_eval (Com.embedU (BaseUCom.H j : BaseUCom dim)) (pureOf dim f))) = _
  -- stage 1: the Hadamard
  rw [show c_eval (Com.embedU (BaseUCom.H j : BaseUCom dim)) (pureOf dim f)
        = (a • v0 + b • v1) * (a • v0 + b • v1)ᴴ from by
      show uc_eval (BaseUCom.H j : BaseUCom dim) * (f_to_vec dim f * (f_to_vec dim f)ᴴ)
          * (uc_eval (BaseUCom.H j : BaseUCom dim))ᴴ = _
      rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product, hHv]]
  -- stage 2: measure `j`, WRITE the outcome to `s`
  rw [show c_eval (Com.meas j (Com.embedU (BaseUCom.X s)) Com.cskip)
        ((a • v0 + b • v1) * (a • v0 + b • v1)ᴴ)
        = (b • w1) * (b • w1)ᴴ + (a • v0) * (a • v0)ᴴ from by
      show c_eval (Com.embedU (BaseUCom.X s))
          (BaseUCom.proj j dim true * _ * (BaseUCom.proj j dim true)ᴴ)
        + c_eval Com.cskip
          (BaseUCom.proj j dim false * _ * (BaseUCom.proj j dim false)ᴴ) = _
      rw [show BaseUCom.proj j dim true * ((a • v0 + b • v1) * (a • v0 + b • v1)ᴴ)
            * (BaseUCom.proj j dim true)ᴴ = (b • v1) * (b • v1)ᴴ from by
          rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product, Matrix.mul_add,
            Matrix.mul_smul, Matrix.mul_smul, hp1v0, hp1v1]
          simp only [smul_zero, zero_add],
        show BaseUCom.proj j dim false * ((a • v0 + b • v1) * (a • v0 + b • v1)ᴴ)
            * (BaseUCom.proj j dim false)ᴴ = (a • v0) * (a • v0)ᴴ from by
          rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product, Matrix.mul_add,
            Matrix.mul_smul, Matrix.mul_smul, hp0v0, hp0v1]
          simp only [smul_zero, add_zero]]
      congr 1
      show uc_eval (BaseUCom.X s : BaseUCom dim) * ((b • v1) * (b • v1)ᴴ)
          * (uc_eval (BaseUCom.X s : BaseUCom dim))ᴴ = _
      rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product, Matrix.mul_smul, hXv1]]
  -- stage 3: measure the RECORD slot `s`; the fixup and the reset run in the `1` branch only
  show c_eval (Com.useq Pc (Com.embedU (BaseUCom.X j)))
      (BaseUCom.proj s dim true * _ * (BaseUCom.proj s dim true)ᴴ)
    + c_eval Com.cskip (BaseUCom.proj s dim false * _ * (BaseUCom.proj s dim false)ᴴ) = _
  rw [show BaseUCom.proj s dim true * ((b • w1) * (b • w1)ᴴ + (a • v0) * (a • v0)ᴴ)
        * (BaseUCom.proj s dim true)ᴴ
        = ((1 : ℂ) / 2) • pureOf dim (update (update f j true) s true) from by
      rw [Matrix.mul_add, Matrix.add_mul,
        FormalRV.Shor.MeasuredANDUncompute.conj_outer_product,
        FormalRV.Shor.MeasuredANDUncompute.conj_outer_product,
        Matrix.mul_smul, Matrix.mul_smul, hq1w1, hq1v0]
      simp only [smul_zero, Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero]
      rw [FormalRV.Shor.MeasuredANDUncompute.smul_outer_product, hbb, hw1]
      rfl,
    show BaseUCom.proj s dim false * ((b • w1) * (b • w1)ᴴ + (a • v0) * (a • v0)ᴴ)
        * (BaseUCom.proj s dim false)ᴴ = ((1 : ℂ) / 2) • pureOf dim (update f j false) from by
      rw [Matrix.mul_add, Matrix.add_mul,
        FormalRV.Shor.MeasuredANDUncompute.conj_outer_product,
        FormalRV.Shor.MeasuredANDUncompute.conj_outer_product,
        Matrix.mul_smul, Matrix.mul_smul, hq0w1, hq0v0]
      simp only [smul_zero, Matrix.conjTranspose_zero, Matrix.mul_zero, zero_add]
      rw [FormalRV.Shor.MeasuredANDUncompute.smul_outer_product, haa, hv0]
      rfl]
  show c_eval (Com.embedU (BaseUCom.X j))
      (c_eval Pc (((1 : ℂ) / 2) • pureOf dim (update (update f j true) s true)))
    + ((1 : ℂ) / 2) • pureOf dim (update f j false) = _
  rw [hPfix, c_eval_smul]
  congr 2
  refine c_eval_embedU_pureOf dim _ _ _ ?_
  have hidx : (update (update f j true) s true) j = true := by
    rw [update_neq (update f j true) s j true hjs, update_eq]
  have hupd : update (update (update f j true) s true) j
        (!((update (update f j true) s true) j))
      = update (update f j false) s true := by
    rw [hidx]
    show update (update (update f j true) s true) j false = _
    rw [update_comm (update f j true) s j true false hsj, update_idem]
  rw [f_to_vec_X_uc_eval dim j hj (update (update f j true) s true), hupd]

/-! ## §X4. ★★★★★ AND THEREFORE **NO** `pureOf` DESCRIBES THE RELEASE — `StL_release` IS REFUTED

The old `StL_release` claimed the cell's channel is `pureOf dim f ↦ pureOf dim (relA (3i+2) f)`.
`mxInto_chan_mixture` computes the channel and it is a two-term mixture; the theorem below turns
that into a refutation rather than a "we could not prove it": conjugating by the record projector
splits the mixture, one of the two halves must be `0` on the pure side, and `Tr |g⟩⟨g| = 1` says a
half-weight basis state is not `0`. -/

theorem half_pureOf_ne_zero (dim : Nat) (g : Nat → Bool) :
    ((1 : ℂ) / 2) • pureOf dim g ≠ 0 := by
  intro h
  have ht : Matrix.trace (((1 : ℂ) / 2) • pureOf dim g) = 0 := by rw [h, Matrix.trace_zero]
  rw [Matrix.trace_smul, FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf] at ht
  norm_num at ht

/-- Conjugating a weighted basis state by a wire projector keeps it or kills it, by that wire's
    bit.  The one algebraic step §X4 needs. -/
theorem proj_conj_smul_pureOf (dim s : Nat) (hs : s < dim) (bb : Bool) (z : ℂ) (g : Nat → Bool) :
    BaseUCom.proj s dim bb * (z • pureOf dim g) * (BaseUCom.proj s dim bb)ᴴ
      = if g s = bb then z • pureOf dim g else 0 := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
  by_cases h : g s = bb
  · rw [if_pos h]
    congr 1
    show BaseUCom.proj s dim bb * (f_to_vec dim g * (f_to_vec dim g)ᴴ)
        * (BaseUCom.proj s dim bb)ᴴ = _
    rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product, f_to_vec_proj_eq dim s hs bb g h]
    rfl
  · rw [if_neg h]
    show z • (BaseUCom.proj s dim bb * (f_to_vec dim g * (f_to_vec dim g)ᴴ)
        * (BaseUCom.proj s dim bb)ᴴ) = 0
    rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product, f_to_vec_proj_neq dim s hs bb g h]
    simp

/-- **★★★★★ THE MIXTURE IS NOT PURE.**  ∀ `g`: the two-term output of §X3 differs from
`pureOf dim g`.  ⇒ the release cell has NO entry in the `pureOf → pureOf` ledger `StL`, so the old
`StL_release` is REFUTED and not merely unproved. -/
theorem mxInto_output_not_pureOf (dim j s : Nat) (hs : s < dim) (hjs : j ≠ s)
    (f : Nat → Bool) (hf : f s = false) (g : Nat → Bool) :
    ((1 : ℂ) / 2) • pureOf dim (update (update f j false) s true)
      + ((1 : ℂ) / 2) • pureOf dim (update f j false) ≠ pureOf dim g := by
  have hsj : s ≠ j := Ne.symm hjs
  have hv0s : (update f j false) s = false := by rw [update_neq f j s false hsj, hf]
  have h1s : (update (update f j false) s true) s = true := update_eq _ s true
  intro h
  have key : ∀ bb : Bool,
      (if (update (update f j false) s true) s = bb then
          ((1 : ℂ) / 2) • pureOf dim (update (update f j false) s true) else 0)
        + (if (update f j false) s = bb then
            ((1 : ℂ) / 2) • pureOf dim (update f j false) else 0)
      = (if g s = bb then (1 : ℂ) • pureOf dim g else 0) := by
    intro bb
    rw [← proj_conj_smul_pureOf dim s hs bb _ (update (update f j false) s true),
      ← proj_conj_smul_pureOf dim s hs bb _ (update f j false),
      ← proj_conj_smul_pureOf dim s hs bb (1 : ℂ) g, one_smul, ← h,
      ← Matrix.add_mul, ← Matrix.mul_add]
  by_cases hg : g s = true
  · have hk := key false
    rw [h1s, hv0s, hg] at hk
    simp only [Bool.true_eq_false, if_false, if_true, zero_add] at hk
    exact half_pureOf_ne_zero dim (update f j false) hk
  · simp only [Bool.not_eq_true] at hg
    have hk := key true
    rw [h1s, hv0s, hg] at hk
    simp only [Bool.false_eq_true, if_false, if_true, add_zero] at hk
    exact half_pureOf_ne_zero dim (update (update f j false) s true) hk

/-! ## §S1. THE STATE LEDGER AND ITS COMPOSITION RULES -/

def StL (dim : Nat) (lenv : VarEnv) (aenv : ArrEnv) (c : Circ)
    (F : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∃ C : BaseCom dim, c.toBaseCom aenv dim lenv 0 = some C
    ∧ ∀ f, c_eval C (pureOf dim f) = pureOf dim (F f)

theorem StL_seq {dim : Nat} {lenv : VarEnv} {aenv : ArrEnv} {a b : Circ}
    {Fa Fb : (Nat → Bool) → (Nat → Bool)}
    (ha : StL dim lenv aenv a Fa) (hb : StL dim lenv aenv b Fb) :
    StL dim lenv aenv (a ⨾ b) (fun f => Fb (Fa f)) := by
  obtain ⟨A, hA, hAv⟩ := ha
  obtain ⟨B, hB, hBv⟩ := hb
  refine ⟨Com.useq A B, ?_, fun f => ?_⟩
  · show (match a.toBaseCom aenv dim lenv 0, b.toBaseCom aenv dim lenv 0 with
      | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [hA, hB]
  · show c_eval B (c_eval A (pureOf dim f)) = _
    rw [hAv f, hBv (Fa f)]

theorem StL_skip {dim : Nat} {lenv : VarEnv} {aenv : ArrEnv} :
    StL dim lenv aenv Circ.skip (fun f => f) :=
  ⟨Com.cskip, rfl, fun _ => rfl⟩

/-- ★ **`StL` IS AN INSTANCE OF THE ONE TRAVERSAL** (`FormalRV/QParamSpec/Core/Ledger.lean`) — the
    ENDOMORPHISM ledger on basis-state maps.  `mul` is diagonal-order composition, matching the
    order `c_eval` applies a `⨾`; `one` is the identity map, and its LEFT-unit law is `rfl` by
    eta.  This is the SEMANTIC column's instance: the carrier is a state map, not a count. -/
def stLLedger (dim : Nat) (lenv : VarEnv) (aenv : ArrEnv) :
    FormalRV.QParamSpec.Core.Ledger ((Nat → Bool) → (Nat → Bool)) :=
  FormalRV.QParamSpec.Core.Ledger.ofEndo (StL dim lenv aenv) StL_skip (fun ha hb => StL_seq ha hb)

private theorem sl_elab_ite_pos {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (p : GPred) (a b : Circ) (hp : p.eval eenv aenv = true)
    {F : (Nat → Bool) → (Nat → Bool)}
    (ha : StL dim lenv aenv (elabAt genv aenv f eenv a) F) :
    StL dim lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) F :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_pos (Q := fun c => StL dim lenv aenv c F)
    genv aenv f eenv a b hp ha

private theorem sl_elab_ite_neg {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (p : GPred) (a b : Circ) (hp : p.eval eenv aenv = false)
    {F : (Nat → Bool) → (Nat → Bool)}
    (hbb : StL dim lenv aenv (elabAt genv aenv f eenv b) F) :
    StL dim lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) F :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_neg (Q := fun c => StL dim lenv aenv c F)
    genv aenv f eenv a b hp hbb

theorem StL_unrollAsc (dim : Nat) (lenv : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (F : Nat → (Nat → Bool) → (Nat → Bool))
    (G : Nat → (Nat → Bool) → (Nat → Bool))
    (h0 : G 0 = fun f => f) (hs : ∀ m, G (m+1) = fun f => F m (G m f)) :
    ∀ m, (∀ k, k < m → StL dim lenv aenv (g k) (F k)) →
      StL dim lenv aenv (FormalRV.QParam.unrollAsc g m) (G m) :=
  (stLLedger dim lenv aenv).unrollAsc F G h0 hs

theorem StL_unrollAsc_head_rest (dim : Nat) (lenv : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (F0 : (Nat → Bool) → (Nat → Bool)) (F : Nat → (Nat → Bool) → (Nat → Bool))
    (G : Nat → (Nat → Bool) → (Nat → Bool))
    (hG0 : G 0 = F0) (hGs : ∀ m, G (m+1) = fun f => F m (G m f)) :
    ∀ m, StL dim lenv aenv (g 0) F0 → (∀ k, k < m → StL dim lenv aenv (g (k+1)) (F k)) →
      StL dim lenv aenv (FormalRV.QParam.unrollAsc g (m+1)) (G m) :=
  (stLLedger dim lenv aenv).unrollAsc_head_rest F0 F G hG0 hGs

/-! ## §S2. THE LEAVES -/

def cxA (x y : Nat) (f : Nat → Bool) : Nat → Bool := update f y (xor (f y) (f x))
def ccxA (x y z : Nat) (f : Nat → Bool) : Nat → Bool := update f z (xor (f z) (f x && f y))
def relA (w : Nat) (f : Nat → Bool) : Nat → Bool := update f w false

theorem StL_CX {dim : Nat} {lenv : VarEnv} {aenv : ArrEnv} (a b : GExpr) (x y : Nat)
    (hx : a.eval lenv aenv = x) (hy : b.eval lenv aenv = y)
    (hxd : x < dim) (hyd : y < dim) (hxy : x ≠ y) :
    StL dim lenv aenv (Circ.CX a b) (cxA x y) := by
  refine ⟨_, rfl, fun f => ?_⟩
  show c_eval (Com.embedU (BaseUCom.CNOT (0 + a.eval lenv aenv) (0 + b.eval lenv aenv)))
      (pureOf dim f) = _
  rw [Nat.zero_add, Nat.zero_add, hx, hy]
  exact c_eval_embedU_pureOf dim _ f _ (f_to_vec_CNOT_proved dim x y f hxd hyd hxy)

theorem StL_CCX {dim : Nat} {lenv : VarEnv} {aenv : ArrEnv} (a b c : GExpr) (x y z : Nat)
    (hx : a.eval lenv aenv = x) (hy : b.eval lenv aenv = y) (hz : c.eval lenv aenv = z)
    (hxd : x < dim) (hyd : y < dim) (hzd : z < dim)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    StL dim lenv aenv (Circ.CCX a b c) (ccxA x y z) := by
  refine ⟨_, rfl, fun f => ?_⟩
  show c_eval (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim
      (Gate.CCX (0 + a.eval lenv aenv) (0 + b.eval lenv aenv) (0 + c.eval lenv aenv))))
      (pureOf dim f) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, hx, hy, hz]
  exact c_eval_embedU_pureOf dim _ f _
    (FormalRV.BQAlgo.uc_eval_toUCom_acts_on_basis dim (Gate.CCX x y z)
      ⟨hxd, hyd, hzd, hxy, hxz, hyz⟩ f)

/-! ### §S2b. ★★★★★★ THE RELEASE CELL — **RESTATED**, BECAUSE THE OLD ENTRY IS FALSE

`StL_release` used to read

    StL dim lenv aenv (elabAt genv aenv (f+8) eenv
      (H c ⨾ (measure c c ⨾ cif c ((X t ⨾ (ctrl r (Rz t 0) ⨾ X t)) ⨾ X c)))) (relA (3i+2))

— the carry was measured INTO ITSELF, so the reset cleared the record too, the two outcome branches
coincided, and the channel really was `pureOf → pureOf`.  `GidneyPrograms.measANDNRelease` has FOUR
arguments now and the cell is `measure c s ⨾ cif s …` with `s = cb + i`
(`GidneyPrograms.lean:145/241-268`).  TWO things moved, and both are recorded rather than absorbed:

* the **TERM**: `measure c c` / `cif c` became `measure c s` / `cif s` — `release_elab_eq` below is
  re-derived on the new shape, and it takes a fifth argument;
* the **CLAIM**: §X3 computes the channel and it is a two-term MIXTURE; §X4 proves no `pureOf`
  equals it.  ⇒ `StL_release` is not "unproved", it is REFUTED — `StL_release_refuted`.

⚠ The `|0⟩`-record contract `g s = false` is a HYPOTHESIS of `release_channel` and it is
load-bearing (§X3): without it the guard reads `false` on the branch that measured `1`, the reset
never fires, and half the weight leaves the carry SET. -/

theorem release_elab_eq {aenv : ArrEnv} (eenv : VarEnv) (fu : Nat) (r t c s : GExpr) :
    elabAt genv aenv (fu + 8) eenv
        (Circ.H c ⨾ (Circ.measure c s ⨾ Circ.cif s
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t)) ⨾ Circ.X c)))
      = mxIntoCell (.lit (c.eval eenv aenv)) (.lit (s.eval eenv aenv))
          (maFix (.lit (r.eval eenv aenv)) (.lit (t.eval eenv aenv))) := by
  rw [show fu + 8 = fu+1+1+1+1+1+1+1+1 from rfl]
  rfl

/-- **★★★★★★ THE RELEASE CELL'S CHANNEL, ON THE ELABORATE — THE HONEST TWO-TERM MIXTURE.**

The replacement for `StL_release`.  `sl` is the RECORD SLOT (`cb + i` at the call sites); it is a
free parameter because `measAdder_W` constrains it in NO way — see §S6a. -/
theorem release_channel {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (fu : Nat)
    (r t c s : GExpr) (i sl : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) (hs : s.eval eenv aenv = sl)
    (hd : 3*i+2 < dim) (hsd : sl < dim) (hsc : sl ≠ 3*i+2) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom aenv dim
        (elabAt genv aenv (fu + 8) eenv
          (Circ.H c ⨾ (Circ.measure c s ⨾ Circ.cif s
            ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t)) ⨾ Circ.X c)))) lenv 0
        = some C
      ∧ ∀ g : Nat → Bool, g sl = false →
          c_eval C (pureOf dim g)
            = ((1 : ℂ) / 2) • pureOf dim (update (relA (3*i+2) g) sl true)
              + ((1 : ℂ) / 2) • pureOf dim (relA (3*i+2) g) := by
  rw [release_elab_eq eenv fu r t c s, hr, ht, hc, hs]
  have hfix := maFix_fixes_smul_pureOf dim aenv lenv 0 (GExpr.lit (3*i)) (GExpr.lit (3*i+1))
    (by show 0 + 3*i < dim; omega) (by show 0 + (3*i+1) < dim; omega)
    (by show 3*i ≠ 3*i+1; omega) _
    (maFix_toBaseCom dim aenv lenv 0 (GExpr.lit (3*i)) (GExpr.lit (3*i+1)))
  have hlow := mxIntoCell_toBaseCom dim aenv lenv (GExpr.lit (3*i+2)) (GExpr.lit sl)
    (maFix (GExpr.lit (3*i)) (GExpr.lit (3*i+1))) _
    (maFix_toBaseCom dim aenv lenv 0 (GExpr.lit (3*i)) (GExpr.lit (3*i+1)))
  rw [Nat.zero_add] at hlow
  refine ⟨_, hlow, fun g hg => ?_⟩
  exact mxInto_chan_mixture dim (3*i+2) sl hd hsd (Ne.symm hsc) _ hfix g hg

/-- **★★★★★★ `StL_release` IS REFUTED.**  ∀ `F`: the release cell has NO entry in the
`pureOf → pureOf` ledger.  ⇒ every `StL` theorem the reverse sweep used to be built from is gone,
and it is gone for a REASON that is proved here, not for want of a proof. -/
theorem StL_release_refuted {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (fu : Nat)
    (r t c s : GExpr) (i sl : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) (hs : s.eval eenv aenv = sl)
    (hd : 3*i+2 < dim) (hsd : sl < dim) (hsc : sl ≠ 3*i+2)
    (F : (Nat → Bool) → (Nat → Bool)) :
    ¬ StL dim lenv aenv (elabAt genv aenv (fu + 8) eenv
        (Circ.H c ⨾ (Circ.measure c s ⨾ Circ.cif s
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t)) ⨾ Circ.X c)))) F := by
  intro hSt
  obtain ⟨C, hC, hv⟩ := hSt
  obtain ⟨C', hC', hv'⟩ :=
    release_channel eenv lenv fu r t c s i sl hr ht hc hs hd hsd hsc
  rw [hC] at hC'
  rw [← Option.some.inj hC'] at hv'
  exact mxInto_output_not_pureOf dim (3*i+2) sl hsd (Ne.symm hsc) (fun _ => false) rfl
    (F (fun _ => false)) ((hv' (fun _ => false) rfl).symm.trans (hv (fun _ => false)))

/-! ## §S3. THE CLOSED-FORM STATE ACTION -/

def vFirst (f : Nat → Bool) : Nat → Bool := cxA 2 4 (cxA 2 3 (ccxA 0 1 2 f))

def vInt (i : Nat) (f : Nat → Bool) : Nat → Bool :=
  cxA (3*i+2) (3*(i+1)+1) (cxA (3*i+2) (3*(i+1))
    (cxA (3*(i-1)+2) (3*i+2) (ccxA (3*i) (3*i+1) (3*i+2) f)))

def vLast (i : Nat) (f : Nat → Bool) : Nat → Bool :=
  cxA (3*(i-1)+2) (3*i+2) (ccxA (3*i) (3*i+1) (3*i+2) f)

def vFwd : Nat → (Nat → Bool) → (Nat → Bool)
  | 0 => vFirst
  | m+1 => fun f => vInt (m+1) (vFwd m f)

def vCas : Nat → (Nat → Bool) → (Nat → Bool)
  | 0 => fun f => f
  | m+1 => fun f => cxA (3*m) (3*m+1) (vCas m f)

def vMLast (i : Nat) (f : Nat → Bool) : Nat → Bool :=
  relA (3*i+2) (cxA (3*(i-1)+2) (3*i+2) f)

def vMInt (i : Nat) (f : Nat → Bool) : Nat → Bool :=
  relA (3*i+2) (cxA (3*(i-1)+2) (3*i+2) (cxA (3*i+2) (3*(i+1)) (cxA (3*i+2) (3*(i+1)+1) f)))

def vMFirst (f : Nat → Bool) : Nat → Bool := relA 2 (cxA 2 3 (cxA 2 4 f))

def vRevSeg (j : Nat) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0 => fun f => f
  | m+1 => fun f => vMInt (j - m) (vRevSeg j m f)

def vAll (j : Nat) (f : Nat → Bool) : Nat → Bool :=
  vMFirst (vRevSeg j j (vMLast (j+1) (vCas (j+2) (vLast (j+1) (vFwd j f)))))

/-! ## §S4. THE PER-GADGET LEDGER — one entry per `MeasAdderSpace` §W3 entry -/

theorem StL_gidneyFirst {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (mp : MapExpr) (hm : mp.isId = true) (hd : 4 < dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args mp))
      vFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show StL dim lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args mp)) _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody]
  exact StL_seq (Fa := fun f => cxA 2 3 (ccxA 0 1 2 f)) (Fb := cxA 2 4)
    (StL_seq (Fa := ccxA 0 1 2) (Fb := cxA 2 3)
      (StL_CCX _ _ _ 0 1 2 rfl rfl rfl (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))
      (StL_CX _ _ 2 3 rfl rfl (by omega) (by omega) (by omega)))
    (StL_CX _ _ 2 4 rfl rfl (by omega) (by omega) (by omega))

theorem StL_gidneyInterior {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i) (hi0 : i ≠ 0)
    (hd : 3*i+4 < dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" [iE] mp))
      (vInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyInterior_defines
  show StL dim lenv aenv (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" [iE] mp)) _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 4) eenv hfind [iE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi]
  exact StL_seq
    (Fa := fun f => cxA (3*i+2) (3*(i+1)) (cxA (3*(i-1)+2) (3*i+2) (ccxA (3*i) (3*i+1) (3*i+2) f)))
    (Fb := cxA (3*i+2) (3*(i+1)+1))
    (StL_seq (Fa := fun f => cxA (3*(i-1)+2) (3*i+2) (ccxA (3*i) (3*i+1) (3*i+2) f))
      (Fb := cxA (3*i+2) (3*(i+1)))
      (StL_seq (Fa := ccxA (3*i) (3*i+1) (3*i+2)) (Fb := cxA (3*(i-1)+2) (3*i+2))
        (StL_CCX _ _ _ (3*i) (3*i+1) (3*i+2) rfl rfl rfl (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega))
        (StL_CX _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega) (by omega)))
      (StL_CX _ _ (3*i+2) (3*(i+1)) rfl rfl (by omega) (by omega) (by omega)))
    (StL_CX _ _ (3*i+2) (3*(i+1)+1) rfl rfl (by omega) (by omega) (by omega))

theorem StL_gidneyLast {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i) (hi0 : i ≠ 0)
    (hd : 3*i+2 < dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" [iE] mp))
      (vLast i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyLast_defines
  show StL dim lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" [iE] mp)) _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 3 = f+2+1 from rfl]
  exact StL_seq (Fa := ccxA (3*i) (3*i+1) (3*i+2)) (Fb := cxA (3*(i-1)+2) (3*i+2))
    (StL_CCX _ _ _ (3*i) (3*i+1) (3*i+2) rfl rfl rfl (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))
    (sl_elab_ite_pos eenv lenv (f+1) _ _ _
      (show (GPred.nonzero (GExpr.lit i)).eval eenv aenv = true by
        show (i != 0) = true; simp [hi0])
      (StL_CX _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega) (by omega)))

theorem StL_finalCxCascade {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (nv : Nat) (hnE : nE.eval eenv aenv = nv)
    (hd : ∀ k, k < nv → 3*k+1 < dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] mp))
      (vCas nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := finalCxCascade_defines
  show StL dim lenv aenv (elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] mp)) _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show StL dim lenv aenv (FormalRV.QParam.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)) (vCas nv)
  rw [Nat.sub_zero, hnE]
  refine StL_unrollAsc dim lenv aenv (fun k => cxA (3*k) (3*k+1)) vCas rfl (fun _ => rfl) nv
    (fun k hk => ?_)
  rw [show (0:Nat) + k = k from Nat.zero_add k]
  exact StL_CX _ _ (3*k) (3*k+1) rfl rfl (by have := hd k hk; omega) (hd k hk) (by omega)

/-! ### ⚠⚠⚠ §S4b. THE THREE REVERSE-SWEEP CELLS HAVE **NO** `StL` ENTRY ANY MORE

`StL_gidneyMeasLastRev` (`vMLast i`), `StL_gidneyMeasInteriorRev` (`vMInt i`) and
`StL_gidneyMeasFirstRev` (`vMFirst`) each ended in `StL_release`.  `StL_release_refuted` (§S2b)
proves that entry does not exist, so these three cannot be restated in `StL` either: each of them
composes a `CX` prefix — whose channel IS pure — with a cell whose channel provably is not, and
`StL_seq` would have to produce a pure output from a mixed one.

⇒ They are REMOVED rather than weakened.  What replaces them is `release_channel`, which gives the
cells' channels exactly, plus the two hypotheses the composite needs and `measAdder_W` does not
supply (§S6a).  ⚠ Their bit functions `vMLast` / `vMInt` / `vMFirst` / `vRevSeg` / `vAll` are KEPT
(§S3): they are still the QUBIT half of the answer, they are what `measAdder_classical_S` is stated
about, and §S7's handoff to `FormalRV.BQAlgo` is unaffected — what is gone is the claim that the
density channel is `pureOf` of them. -/

/-! ## §S5. THE COMPOSITE GADGETS -/

theorem StL_gidneyForwardProp {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (mE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j : Nat)
    (hmE : mE.eval eenv aenv = j + 1) (hdim : 3*j+6 <= dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] mp))
      (vFwd j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show StL dim lenv aenv
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] mp)) _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show StL dim lenv aenv (FormalRV.QParam.unrollAsc
      (fun k => elabAt genv aenv (f+6) (("i", (0:Nat) + k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
          (Circ.call "gidneyFirst" [] MapExpr.idM)))
      (mE.eval eenv aenv - 0)) (vFwd j)
  rw [hmE, Nat.sub_zero]
  refine StL_unrollAsc_head_rest dim lenv aenv vFirst (fun k => vInt (k+1)) vFwd rfl
    (fun _ => rfl) j ?_ ?_
  · exact sl_elab_ite_neg _ lenv (f+5) _ _ _ rfl
      (StL_gidneyFirst (("i", (0:Nat) + 0) :: eenv) lenv (f+1) _ _ rfl (by omega))
  · intro k hk
    refine sl_elab_ite_pos _ lenv (f+5) _ _ _ rfl
      (StL_gidneyInterior (("i", (0:Nat) + (k+1)) :: eenv) lenv f _ _ rfl (k+1) ?_ (by omega)
        (by omega))
    show (0:Nat) + (k+1) = k+1
    omega

theorem StL_gidneyForward {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2)
    (hdim : 3*j+6 <= dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] mp))
      (fun f => vLast (j+1) (vFwd j f)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  show StL dim lenv aenv (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] mp)) _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine StL_seq (Fa := vFwd j) (Fb := vLast (j+1))
    (StL_gidneyForwardProp eenv lenv f _ _ rfl j ?_ hdim)
    (StL_gidneyLast eenv lenv (f+4) _ _ rfl (j+1) ?_ (by omega) (by omega))
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega

/-! ### ⚠⚠⚠ §S5b. `StL_gidneyMeasReverse` AND `StL_measAdderProg` GO WITH THEM

Both were built out of §S4b's three cells, so both inherit the refutation.  What survives is the
PURE PREFIX — the forward sweep and the final CX cascade contain no measurement at all — and it is
stated below on the composite the program actually runs before its reverse sweep
(`gidneyAddMeasured = gidneyForward ⨾ (finalCxCascade ⨾ gidneyMeasReverse)`,
`GidneyPrograms.lean:269`).

⚠ HONEST ABOUT SHAPE: `⨾` is `infixr`, so `gidneyForward ⨾ finalCxCascade` is a RE-ASSOCIATION of
the body's first two calls, not a literal subterm.  It is the same circuit, and saying so here is
cheaper than pretending the parenthesisation does not matter. -/

/-- **★★★★★ THE PURE PREFIX'S LEDGER ENTRY — the surviving half of `StL_measAdderProg`.** -/
theorem StL_measAdder_prefix {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2) (hdim : 3*j+6 <= dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 18) eenv
        (Circ.call "gidneyForward" [GExpr.var "n"] MapExpr.idM
          ⨾ Circ.call "finalCxCascade" [GExpr.var "n"] MapExpr.idM))
      (fun g => vCas (j+2) (vLast (j+1) (vFwd j g))) := by
  rw [show f + 18 = f+17+1 from rfl]
  exact StL_seq (Fa := fun g => vLast (j+1) (vFwd j g)) (Fb := vCas (j+2))
    (StL_gidneyForward eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn hdim)
    (StL_finalCxCascade eenv lenv (f+14) (GExpr.var "n") MapExpr.idM rfl (j+2) hn
      (fun k hk => by omega))

/-! ## §S6. THE LOWERING'S CHANNEL — **THE PURE FORM IS REFUTED**, AND WHAT REPLACES IT

`measAdder_lowering_channel` claimed `c_eval C (pureOf dim f) = pureOf dim (vAll j f)`.  It cannot
hold: the program contains `n` X-basis releases, each of which (§X3/§X4) turns a basis state into a
two-term MIXTURE that no `pureOf` equals, and no later gate reads the record slots back.  So the
claim is REFUTED at the cell, and it is replaced here by the shape that IS true — a uniform mixture
over the record band, with the qubit content still `vAll j f`. -/

/-- **★★★★★★ THE ONE-RELEASE CASE IS EXACTLY §X3.**  So `bandMix` is not a guess about the shape:
its `m = 1` instance is the proved channel of the shipped release cell, slot and all. -/
theorem bandMix_one_is_the_release (dim cb : Nat) (g : Nat → Bool) :
    bandMix dim cb 1 g
      = ((1 : ℂ) / 2) • pureOf dim g + ((1 : ℂ) / 2) • pureOf dim (update g (cb + 0) true) := by
  show ((1 : ℂ) / 2) • (pureOf dim g + pureOf dim (update g (cb + 0) true)) = _
  rw [smul_add]

/-! ### §S6a. ★★★ THE TWO HYPOTHESES THE TRUTH NEEDS — AND `measAdder_W` NOW SUPPLIES BOTH

⚠⚠ **THIS SECTION USED TO READ "AND `measAdder_W` SUPPLIES NEITHER".  IT WAS RIGHT, AND THE REPAIR
LANDED IN `W` ON 2026-08-18** (`MeasAdder.lean` §1).  The release cell needs, per §X3:

1. **`cb + i ≠ 3i+2` and `cb + i < dim`** — the slot is a real, in-range wire distinct from the
   carry it releases; and
2. **`f (cb + i) = false`** — the `|0⟩`-record contract, without which the reset never fires.

`W` now carries `3n ≤ cb` (separation ⇒ `cb + i ≥ 3n > 3i+2`) and `cb + n ≤ dim` (containment ⇒
`cb + i < dim`), which is (1) in full; and `Encodes` now carries the record contract, which is (2).
⇒ §S6b's composition below is UNCONDITIONAL at every `W`-admitted point, and the two theorems that
follow are kept as the RECORD of why the strengthening was necessary rather than optional: they
exhibit the configuration `env2 = [("n",2),("cb",0)]` that the old `W` admitted and at which the
release is provably wrong.

★ Both are still live facts about `env2`, they are simply no longer facts about a `W`-admitted
point: `measAdder_Encodes_forces_dirty_record` now says that at `cb = 0` the `Encodes` precondition
is CONTRADICTORY (it demands `f (cb+0) = false` and `f (read_idx 0) = a.testBit 0`, and `cb+0` IS
`read_idx 0`), which is the sharpest possible statement that `cb = 0` had to go. -/

/-! ⚠⚠★ **THE COLLISION IS GONE, AND THESE THREE THEOREMS ARE WITHDRAWN AS FACTS AND KEPT AS
HISTORY (2026-08-19).**

`measAdder_record_band_collides_at_env2` said `cbOf env2 + 0 = read_idx 0` and
`cbOf env2 + 1 = target_idx 0` — true when `env2` bound `("cb", 0)` and the record band sat ON the
data band.  `measAdder_Encodes_forces_dirty_record` and `measAdder_Encodes_unsatisfiable_at_env2`
were its consequences: at that base the `Encodes` precondition demanded `f (cb+0) = false` and
`f (read_idx 0) = a.testBit 0` of the SAME wire.

★ All three are now FALSE, and that is the repair landing rather than a regression: the program
derives its record base from its own qubit width, so `cbOf env2 = 6` while `read_idx 0 = 0` and
`target_idx 0 = 1`.  There is no `cb` a caller can choose to recreate the overlap.  What replaces
them is the disjointness itself, pinned by `rfl` so that a base that ever descends into the data
band breaks this file loudly. -/

/-- ★★ **THE BANDS ARE DISJOINT AT `env2`** — the three numbers, measured. -/
theorem measAdder_record_band_is_disjoint_at_env2 :
    cbOf env2 = 6 ∧ FormalRV.BQAlgo.read_idx 0 = 0 ∧ FormalRV.BQAlgo.target_idx 0 = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- ★★ **AND THEREFORE `Encodes env2` IS SATISFIABLE AGAIN.**  The contradiction the two
    withdrawn theorems derived was that `Encodes`'s sixth clause (`f (cb+i) = false`, the
    |0>-record contract) and its third (`f (read_idx 0) = a.testBit 0`) constrained the SAME
    wire at `cb = 0`.  They are different wires now, and this is the one-line reason:
    the record base clears the data band by construction. -/
theorem measAdder_Encodes_record_and_read_are_different_wires :
    cbOf env2 + 0 ≠ FormalRV.BQAlgo.read_idx 0 := by
  rw [show cbOf env2 = 6 from rfl, show FormalRV.BQAlgo.read_idx 0 = 0 from rfl]
  omega

/-! ## §M. ★★★★★★ THE MIXTURE LEDGER — THE COMPOSITION OVER `n` RELEASES, CLOSED

`StL` cannot carry the reverse sweep: its value is a `pureOf → pureOf` map and §X4 PROVES the
release has no such entry.  What the sweep does have is a value in `bandMix` — the uniform mixture
over the record slots it writes, with ONE qubit content — and THAT composes.

★★★ **WHY IT COMPOSES, AND WHY IT DID NOT BEFORE.**  The note this section replaces said the
missing piece was "a frame condition"; the frame condition is exactly `measAdder_W`'s new
`3n ≤ cb`.  Every gate of the program acts on a QUBIT `< 3n`, and every record slot is `≥ cb ≥ 3n`,
so a cell running after a release neither reads nor writes that release's slot.  `Frames` below is
that statement, one predicate for both halves (`Frames_fixes` derives "does not read" from "does
not write" by instantiating the written value at the value already there).

⚠⚠★★★★★★ **THE PEEL ORDERS DO *NOT* AGREE, AND THIS PARAGRAPH USED TO CLAIM THEY DID.**  It read:
"`bandMix dim cb (m+1)` peels the TOP slot `cb + m`; the reverse sweep releases
`gidneyMeasLastRev (n−1)` FIRST (slot `cb + n − 1`) … then `gidneyMeasFirstRev` (slot `cb`), so the
temporal order of the releases is the outer-to-inner order of the mixture and `MxL_seq` is the
shape the program actually has."  **THAT WAS WRITTEN FOR THE PRE-2026-08-19 ALLOCATION AND IS NOW
FALSE.**  Since slots are allocated in TIME order, `gidneyMeasLastRev` runs first and writes the
BOTTOM slot `cb`; `gidneyMeasFirstRev` runs last and writes the TOP slot `cb + n − 1`.  The
temporal order is now the INNER-TO-OUTER order of the mixture, which is the OPPOSITE of what
`MxL_seq` composes.  ⇒ `MxL_seq` is still true, but its hypotheses are UNSATISFIABLE at the shipped
program — a green-and-dead rule.  What the program satisfies is `MxL_seq'` below ("a runs first and
writes the BOTTOM `m` slots"), and it exists because `bandMix_succ_low` lets the band be peeled
from the bottom at every width.  ★ Both rules have the SAME conclusion; that is the order-blindness,
and it is now a theorem rather than this paragraph's assertion. -/

/-- **`F` IS BLIND AT AND ABOVE `B`.**  It neither writes nor reads any wire `≥ B`.  ★ ONE
predicate for both halves: `Frames_fixes` below gets "does not read" out of "does not write" by
taking the written value to be the value already there. -/
def Frames (B : Nat) (F : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∀ (g : Nat → Bool) (s : Nat) (b : Bool), B ≤ s → F (update g s b) = update (F g) s b

theorem Frames_fixes {B : Nat} {F : (Nat → Bool) → (Nat → Bool)} (h : Frames B F)
    (g : Nat → Bool) (s : Nat) (hs : B ≤ s) : F g s = g s := by
  have h1 := h g s (g s) hs
  rw [update_self] at h1
  have h2 := congrFun h1 s
  rwa [update_eq] at h2

theorem Frames_mono {B B' : Nat} {F : (Nat → Bool) → (Nat → Bool)} (h : Frames B F)
    (hle : B ≤ B') : Frames B' F := fun g s b hs => h g s b (Nat.le_trans hle hs)

theorem Frames_id (B : Nat) : Frames B (fun f => f) := fun _ _ _ _ => rfl

-- ⚠ `F` AND `G` ARE EXPLICIT FOR THE SAME REASON THE WIRES ARE: `fun f => ?G (?F f)` is not a
-- higher-order pattern, so with them implicit Lean solves `?G := the whole thing`, `?F := id` and
-- the composition proof ends up being about a different pair of maps than the one written.
theorem Frames_comp (B : Nat) (F G : (Nat → Bool) → (Nat → Bool))
    (hF : Frames B F) (hG : Frames B G) : Frames B (fun f => G (F f)) := by
  intro g s b hs
  show G (F (update g s b)) = _
  rw [hF g s b hs, hG (F g) s b hs]

-- ⚠ THE WIRE ARGUMENTS ARE EXPLICIT ON PURPOSE.  With them implicit, Lean unifies `Frames B ?F`
-- against the composite it is being fed into and picks `?x := ?y`, so the "proof" typechecks
-- against a DIFFERENT circuit than the one intended (`Frames B (cxA 4 4)` for `vFirst`'s last
-- `CX 2 4`).  That is the wrong-shape-at-the-use-site defect class; making them explicit forbids it.
theorem Frames_relA (B w : Nat) (hw : w < B) : Frames B (relA w) := by
  intro g s b hs
  show update (update g s b) w false = update (update g w false) s b
  exact update_comm g s w b false (by omega)

theorem Frames_cxA (B x y : Nat) (hx : x < B) (hy : y < B) : Frames B (cxA x y) := by
  intro g s b hs
  show update (update g s b) y (xor ((update g s b) y) ((update g s b) x))
      = update (update g y (xor (g y) (g x))) s b
  rw [update_neq g s y b (by omega), update_neq g s x b (by omega)]
  exact update_comm g s y b _ (by omega)

theorem Frames_ccxA (B x y z : Nat) (hx : x < B) (hy : y < B) (hz : z < B) :
    Frames B (ccxA x y z) := by
  intro g s b hs
  show update (update g s b) z (xor ((update g s b) z) ((update g s b) x && (update g s b) y))
      = update (update g z (xor (g z) (g x && g y))) s b
  rw [update_neq g s z b (by omega), update_neq g s x b (by omega),
    update_neq g s y b (by omega)]
  exact update_comm g s z b _ (by omega)

/-! ### §M1. THE BIT FUNCTIONS OF §S3 ARE ALL BLIND ABOVE THE QUBIT BAND -/

theorem Frames_vFirst (B : Nat) (h : 4 < B) : Frames B vFirst :=
  Frames_comp B (fun f => cxA 2 3 (ccxA 0 1 2 f)) (cxA 2 4)
    (Frames_comp B (ccxA 0 1 2) (cxA 2 3)
      (Frames_ccxA B 0 1 2 (by omega) (by omega) (by omega))
      (Frames_cxA B 2 3 (by omega) (by omega)))
    (Frames_cxA B 2 4 (by omega) (by omega))

theorem Frames_vInt (B i : Nat) (h : 3*i+4 < B) : Frames B (vInt i) :=
  Frames_comp B
    (fun f => cxA (3*i+2) (3*(i+1)) (cxA (3*(i-1)+2) (3*i+2) (ccxA (3*i) (3*i+1) (3*i+2) f)))
    (cxA (3*i+2) (3*(i+1)+1))
    (Frames_comp B (fun f => cxA (3*(i-1)+2) (3*i+2) (ccxA (3*i) (3*i+1) (3*i+2) f))
      (cxA (3*i+2) (3*(i+1)))
      (Frames_comp B (ccxA (3*i) (3*i+1) (3*i+2)) (cxA (3*(i-1)+2) (3*i+2))
        (Frames_ccxA B (3*i) (3*i+1) (3*i+2) (by omega) (by omega) (by omega))
        (Frames_cxA B (3*(i-1)+2) (3*i+2) (by omega) (by omega)))
      (Frames_cxA B (3*i+2) (3*(i+1)) (by omega) (by omega)))
    (Frames_cxA B (3*i+2) (3*(i+1)+1) (by omega) (by omega))

theorem Frames_vLast (B i : Nat) (h : 3*i+2 < B) : Frames B (vLast i) :=
  Frames_comp B (ccxA (3*i) (3*i+1) (3*i+2)) (cxA (3*(i-1)+2) (3*i+2))
    (Frames_ccxA B (3*i) (3*i+1) (3*i+2) (by omega) (by omega) (by omega))
    (Frames_cxA B (3*(i-1)+2) (3*i+2) (by omega) (by omega))

theorem Frames_vFwd (B : Nat) : ∀ m, 3*m+4 < B → Frames B (vFwd m) := by
  intro m
  induction m with
  | zero => intro h; exact Frames_vFirst B (by omega)
  | succ m ih =>
      intro h
      exact Frames_comp B (vFwd m) (vInt (m+1)) (ih (by omega)) (Frames_vInt B (m+1) (by omega))

theorem Frames_vCas (B : Nat) : ∀ m, 3*m ≤ B → Frames B (vCas m) := by
  intro m
  induction m with
  | zero => intro _; exact Frames_id B
  | succ m ih =>
      intro h
      exact Frames_comp B (vCas m) (cxA (3*m) (3*m+1)) (ih (by omega))
        (Frames_cxA B (3*m) (3*m+1) (by omega) (by omega))

theorem Frames_vMLast (B i : Nat) (h : 3*i+2 < B) : Frames B (vMLast i) :=
  Frames_comp B (cxA (3*(i-1)+2) (3*i+2)) (relA (3*i+2))
    (Frames_cxA B (3*(i-1)+2) (3*i+2) (by omega) (by omega))
    (Frames_relA B (3*i+2) (by omega))

theorem Frames_vMInt (B i : Nat) (h : 3*i+4 < B) : Frames B (vMInt i) :=
  Frames_comp B
    (fun f => cxA (3*(i-1)+2) (3*i+2) (cxA (3*i+2) (3*(i+1)) (cxA (3*i+2) (3*(i+1)+1) f)))
    (relA (3*i+2))
    (Frames_comp B (fun f => cxA (3*i+2) (3*(i+1)) (cxA (3*i+2) (3*(i+1)+1) f))
      (cxA (3*(i-1)+2) (3*i+2))
      (Frames_comp B (cxA (3*i+2) (3*(i+1)+1)) (cxA (3*i+2) (3*(i+1)))
        (Frames_cxA B (3*i+2) (3*(i+1)+1) (by omega) (by omega))
        (Frames_cxA B (3*i+2) (3*(i+1)) (by omega) (by omega)))
      (Frames_cxA B (3*(i-1)+2) (3*i+2) (by omega) (by omega)))
    (Frames_relA B (3*i+2) (by omega))

theorem Frames_vMFirst (B : Nat) (h : 4 < B) : Frames B vMFirst :=
  Frames_comp B (fun f => cxA 2 3 (cxA 2 4 f)) (relA 2)
    (Frames_comp B (cxA 2 4) (cxA 2 3)
      (Frames_cxA B 2 4 (by omega) (by omega))
      (Frames_cxA B 2 3 (by omega) (by omega)))
    (Frames_relA B 2 (by omega))

theorem Frames_vRevSeg (B j : Nat) (h : 3*j+4 < B) : ∀ m, Frames B (vRevSeg j m) := by
  intro m
  induction m with
  | zero => exact Frames_id B
  | succ m ih =>
      exact Frames_comp B (vRevSeg j m) (vMInt (j - m)) ih (Frames_vMInt B (j - m) (by omega))

/-- ★ The reverse sweep's composite action, named once so the places that need its frame do not
    re-spell it. -/
def vRev (j : Nat) (f : Nat → Bool) : Nat → Bool := vMFirst (vRevSeg j j (vMLast (j+1) f))

theorem Frames_vRev (B j : Nat) (h : 3*j+6 ≤ B) : Frames B (vRev j) :=
  Frames_comp B (fun f => vRevSeg j j (vMLast (j+1) f)) vMFirst
    (Frames_comp B (vMLast (j+1)) (vRevSeg j j)
      (Frames_vMLast B (j+1) (by omega)) (Frames_vRevSeg B j (by omega) j))
    (Frames_vMFirst B (by omega))

theorem Frames_vAll (B j : Nat) (h : 3*j+6 ≤ B) : Frames B (vAll j) :=
  Frames_comp B (fun f => vCas (j+2) (vLast (j+1) (vFwd j f))) (vRev j)
    (Frames_comp B (fun f => vLast (j+1) (vFwd j f)) (vCas (j+2))
      (Frames_comp B (vFwd j) (vLast (j+1))
        (Frames_vFwd B j (by omega)) (Frames_vLast B (j+1) (by omega)))
      (Frames_vCas B (j+2) (by omega)))
    (Frames_vRev B j (by omega))

/-! ### §M2. THE LEDGER, AND ITS TWO COMPOSITION RULES -/

/-- **THE MIXTURE LEDGER.**  `MxL dim lenv aenv base k c F`: the circuit `c` lowers, and on any
basis input whose record slots `[base, base+k)` all start at `0`, its density channel outputs the
uniform mixture over those `k` slots carrying the SINGLE qubit content `F f`.

⚠ At `k = 0` this is exactly `StL` (`bandMix … 0 = pureOf`), so the pure ledger is the empty-record
case of this one and `MxL_of_StL` is the injection, not a translation. -/
def MxL (dim : Nat) (lenv : VarEnv) (aenv : ArrEnv) (base k : Nat) (c : Circ)
    (F : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∃ C : BaseCom dim, c.toBaseCom aenv dim lenv 0 = some C
    ∧ ∀ f : Nat → Bool, (∀ i, i < k → f (base + i) = false) →
        c_eval C (pureOf dim f) = bandMix dim base k (F f)

theorem MxL_of_StL {dim : Nat} {lenv : VarEnv} {aenv : ArrEnv} {c : Circ}
    {F : (Nat → Bool) → (Nat → Bool)} (base : Nat) (h : StL dim lenv aenv c F) :
    MxL dim lenv aenv base 0 c F := by
  obtain ⟨C, hC, hv⟩ := h
  exact ⟨C, hC, fun f _ => hv f⟩

/-- **★★★★★★ THE STEP THAT MAKES THE LEDGER COMPOSE.**  Push a channel that writes the BOTTOM `m`
slots through a mixture already spread over the TOP `k` slots.  ★ The whole proof is superoperator
linearity (`c_eval_add` / `c_eval_smul`) plus `hFb` — and `hFb` is where `3n ≤ cb` is spent: the
later channel must move the top slots along unchanged. -/
theorem MxL_push {dim : Nat} (base m : Nat) (B : BaseCom dim)
    (Fb : (Nat → Bool) → (Nat → Bool))
    (hB : ∀ h : Nat → Bool, (∀ i, i < m → h (base + i) = false) →
        c_eval B (pureOf dim h) = bandMix dim base m (Fb h))
    (hFb : Frames (base + m) Fb) :
    ∀ (k : Nat) (g : Nat → Bool), (∀ i, i < m → g (base + i) = false) →
      c_eval B (bandMix dim (base + m) k g) = bandMix dim base (m + k) (Fb g) := by
  intro k
  induction k with
  | zero => intro g hg; exact hB g hg
  | succ k ih =>
      intro g hg
      show c_eval B (((1 : ℂ) / 2) • (bandMix dim (base + m) k g
          + bandMix dim (base + m) k (update g (base + m + k) true))) = _
      rw [c_eval_smul, c_eval_add, ih g hg,
        ih (update g (base + m + k) true)
          (fun i hi => by
            rw [update_neq g (base + m + k) (base + i) true (by omega)]; exact hg i hi),
        hFb g (base + m + k) true (by omega)]
      show _ = ((1 : ℂ) / 2) • (bandMix dim base (m + k) (Fb g)
          + bandMix dim base (m + k) (update (Fb g) (base + (m + k)) true))
      rw [show base + (m + k) = base + m + k from by omega]

/-- **★★★★★★ THE COMPOSITION RULE.**  `a` runs first and writes the TOP `k` slots
`[base+m, base+m+k)`; `b` runs second and writes the BOTTOM `m` slots `[base, base+m)`.  Together
they write `[base, base+m+k)` with the composed qubit action.  Both actions must be blind above
`B ≤ base` — which is `measAdder_W`'s `3n ≤ cb` at every use site below. -/
theorem MxL_seq {dim : Nat} {lenv : VarEnv} {aenv : ArrEnv} (B base m k : Nat)
    {a b : Circ} (Fa Fb : (Nat → Bool) → (Nat → Bool))
    (hB : B ≤ base)
    (ha : MxL dim lenv aenv (base + m) k a Fa)
    (hb : MxL dim lenv aenv base m b Fb)
    (hFa : Frames B Fa) (hFb : Frames B Fb) :
    MxL dim lenv aenv base (m + k) (a ⨾ b) (fun f => Fb (Fa f)) := by
  obtain ⟨A, hA, hAv⟩ := ha
  obtain ⟨Bc, hBc, hBv⟩ := hb
  refine ⟨Com.useq A Bc, ?_, fun f hf => ?_⟩
  · show (match a.toBaseCom aenv dim lenv 0, b.toBaseCom aenv dim lenv 0 with
      | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [hA, hBc]
  · show c_eval Bc (c_eval A (pureOf dim f)) = _
    rw [hAv f (fun i hi => by
      rw [show base + m + i = base + (m + i) from by omega]
      exact hf (m + i) (by omega))]
    exact MxL_push base m Bc Fb hBv (Frames_mono hFb (by omega)) k (Fa f)
      (fun i hi => by
        rw [Frames_fixes hFa f (base + i) (by omega)]
        exact hf i (by omega))

/-- **★★★★★★ THE ASCENDING PUSH — THE ONE THE SHIPPED PROGRAM NEEDS.**  Push a channel `B` that
writes the TOP `k` slots `[T, T+k)` through a mixture already spread over the BOTTOM `m` slots
`[base, base+m)`, where `base + m = T`.

⚠ **THIS IS NOT `MxL_push` WITH THE ARGUMENTS SWAPPED, AND THREE INDUCTIONS FAIL BEFORE THIS ONE.**
`bandMix` is defined peeling the TOP slot, so pushing through a BOTTOM-indexed mixture cannot
peel where the definition does.  Inducting on `m` peeling the top of the lower band leaves an
INTERIOR hole; inducting on `k` changes `hB`'s shape because `hB` is indexed by `k` and the circuit
`B` is fixed.  What works is `bandMix_succ_low` (`MeasAdder.lean`): peel the BOTTOM slot `base`,
re-base the residual band to `base+1`, and induct on `m` with the TOP base `T` HELD FIXED — the
step goes `(base, m+1) → (base+1, m)` and `(base+1) + m = base + (m+1) = T`, so `hB` never moves.
★ `hFb` is spent exactly once, to commute `Fb` past the bottom-slot write; that is where
`measAdder_W`'s `3n ≤ cb` is cashed. -/
theorem MxL_push' {dim : Nat} (Bw T k : Nat) (Bc : BaseCom dim)
    (Fb : (Nat → Bool) → (Nat → Bool))
    (hB : ∀ h : Nat → Bool, (∀ i, i < k → h (T + i) = false) →
        c_eval Bc (pureOf dim h) = bandMix dim T k (Fb h))
    (hFb : Frames Bw Fb) :
    ∀ (m base : Nat), base + m = T → Bw ≤ base →
      ∀ g : Nat → Bool, (∀ i, i < k → g (T + i) = false) →
        c_eval Bc (bandMix dim base m g) = bandMix dim base (m + k) (Fb g) := by
  intro m
  induction m with
  | zero =>
      intro base hT _ g hg
      have hbT : base = T := by omega
      subst hbT
      show c_eval Bc (pureOf dim g) = bandMix dim base (0 + k) (Fb g)
      rw [Nat.zero_add]
      exact hB g hg
  | succ m ih =>
      intro base hT hBw g hg
      have hg' : ∀ i, i < k → update g base true (T + i) = false := fun i hi => by
        rw [update_neq g base (T + i) true (by omega)]; exact hg i hi
      rw [bandMix_succ_low dim base m g, c_eval_smul, c_eval_add,
        ih (base + 1) (by omega) (by omega) g hg,
        ih (base + 1) (by omega) (by omega) (update g base true) hg',
        hFb g base true (by omega),
        show m + 1 + k = (m + k) + 1 from by omega,
        bandMix_succ_low dim base (m + k) (Fb g)]

/-- **★★★★★★ THE ASCENDING COMPOSITION RULE — WHAT `gidneyMeasReverse` ACTUALLY SATISFIES.**  `a`
runs FIRST and writes the BOTTOM `m` slots `[base, base+m)`; `b` runs SECOND and writes the TOP `k`
slots `[base+m, base+m+k)`.  Exactly `MxL_seq`'s conclusion, exactly the opposite slot convention.

⚠ `MxL_seq` is not wrong — it is UNINSTANTIABLE at the shipped program (see §M2's header), because
the reverse sweep allocates its record slots in TIME order.  Keeping both, with the same
conclusion, is what makes "the mixture does not see the release order" a checkable statement rather
than a docstring.

★ `N` is a separate argument with `hN : m + k = N` rather than a literal `m + k` because the use
sites need the total in the form `j+2`, and `1 + (j+1)` is not DEFEQ to `j+2` (`Nat.add` recurses
on the right).  Threading the equation is the difference between a rule that applies and one that
needs a `rw` on the goal at every call. -/
theorem MxL_seq' {dim : Nat} {lenv : VarEnv} {aenv : ArrEnv} (Bw base m k N : Nat)
    {a b : Circ} (Fa Fb : (Nat → Bool) → (Nat → Bool))
    (hBw : Bw ≤ base) (hN : m + k = N)
    (ha : MxL dim lenv aenv base m a Fa)
    (hb : MxL dim lenv aenv (base + m) k b Fb)
    (hFa : Frames Bw Fa) (hFb : Frames Bw Fb) :
    MxL dim lenv aenv base N (a ⨾ b) (fun f => Fb (Fa f)) := by
  subst hN
  obtain ⟨A, hA, hAv⟩ := ha
  obtain ⟨Bc, hBc, hBv⟩ := hb
  refine ⟨Com.useq A Bc, ?_, fun f hf => ?_⟩
  · show (match a.toBaseCom aenv dim lenv 0, b.toBaseCom aenv dim lenv 0 with
      | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [hA, hBc]
  · show c_eval Bc (c_eval A (pureOf dim f)) = _
    rw [hAv f (fun i hi => hf i (by omega))]
    exact MxL_push' Bw (base + m) k Bc Fb hBv hFb m base rfl hBw (Fa f)
      (fun i hi => by
        rw [Frames_fixes hFa f (base + m + i) (by omega),
          show base + m + i = base + (m + i) from by omega]
        exact hf (m + i) (by omega))

/-- ★ The specialisation the program uses everywhere a MEASUREMENT-FREE prefix meets a measured
tail: `a` writes no slot at all.  ⚠ Built from `MxL_seq` at `k = 0`, where the two conventions
COINCIDE — the top band `[base+m, base+m)` is empty, so there is nothing for the order to be
wrong about. -/
theorem MxL_pure_seq {dim : Nat} {lenv : VarEnv} {aenv : ArrEnv} (B base m : Nat)
    {a b : Circ} (Fa Fb : (Nat → Bool) → (Nat → Bool))
    (hB : B ≤ base)
    (ha : StL dim lenv aenv a Fa) (hb : MxL dim lenv aenv base m b Fb)
    (hFa : Frames B Fa) (hFb : Frames B Fb) :
    MxL dim lenv aenv base m (a ⨾ b) (fun f => Fb (Fa f)) :=
  MxL_seq B base m 0 Fa Fb hB (MxL_of_StL (base + m) ha) hb hFa hFb

/-! ### §M3. THE RELEASE CELL, AND THE THREE REVERSE-SWEEP GADGETS -/

/-- **★★★★★ THE RELEASE CELL'S LEDGER ENTRY.**  `bandMix … sl 1` IS `release_channel`'s two-term
mixture (`bandMix_one_is_the_release`), so this is a change of presentation and not a second
claim. -/
theorem MxL_release {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (fu : Nat)
    (r t c s : GExpr) (i sl : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) (hs : s.eval eenv aenv = sl)
    (hd : 3*i+2 < dim) (hsd : sl < dim) (hsc : sl ≠ 3*i+2) :
    MxL dim lenv aenv sl 1
      (elabAt genv aenv (fu + 8) eenv
        (Circ.H c ⨾ (Circ.measure c s ⨾ Circ.cif s
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t)) ⨾ Circ.X c))))
      (relA (3*i+2)) := by
  obtain ⟨C, hC, hv⟩ := release_channel eenv lenv fu r t c s i sl hr ht hc hs hd hsd hsc
  refine ⟨C, hC, fun f hf => ?_⟩
  have hf0 : f sl = false := by have h := hf 0 (by omega); rwa [Nat.add_zero] at h
  rw [hv f hf0]
  show _ = ((1 : ℂ) / 2) • (pureOf dim (relA (3*i+2) f)
      + pureOf dim (update (relA (3*i+2) f) (sl + 0) true))
  rw [Nat.add_zero, smul_add]
  exact add_comm _ _

theorem MxL_gidneyMeasLastRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (fu : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i cb : Nat)
    (hi : iE.eval eenv aenv = i) (hcb : cbE.eval eenv aenv = cb) (hi0 : i ≠ 0)
    (hbnd : 3*i+2 < cb) (hd : 3*i+2 < dim) (hsd : cb < dim) :
    MxL dim lenv aenv cb 1
      (elabAt genv aenv (fu + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
      (vMLast i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show MxL dim lenv aenv cb 1
    (elabAt genv aenv (fu + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) _
  rw [FormalRV.QParam.elab_call_idM genv aenv (fu + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hcb, show fu + 9 = fu+8+1 from rfl]
  exact MxL_pure_seq cb cb 1 (cxA (3*(i-1)+2) (3*i+2)) (relA (3*i+2)) (by omega)
    (sl_elab_ite_pos eenv lenv (fu+7) _ _ _
      (show (GPred.nonzero (GExpr.lit i)).eval eenv aenv = true by
        show (i != 0) = true; simp [hi0])
      (StL_CX _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega) (by omega)))
    (MxL_release eenv lenv fu _ _ _ _ i cb rfl rfl rfl rfl hd hsd (by omega))
    (Frames_cxA cb (3*(i-1)+2) (3*i+2) (by omega) (by omega))
    (Frames_relA cb (3*i+2) (by omega))

theorem MxL_gidneyMeasInteriorRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (fu : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i cb : Nat)
    (hi : iE.eval eenv aenv = i) (hcb : cbE.eval eenv aenv = cb) (hi0 : i ≠ 0)
    (hbnd : 3*i+4 < cb) (hd : 3*i+4 < dim) (hsd : cb < dim) :
    MxL dim lenv aenv cb 1
      (elabAt genv aenv (fu + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
      (vMInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasInteriorRev_defines
  show MxL dim lenv aenv cb 1
    (elabAt genv aenv (fu + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp)) _
  rw [FormalRV.QParam.elab_call_idM genv aenv (fu + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hcb, show fu + 11 = fu+8+1+1+1 from rfl]
  exact MxL_pure_seq cb cb 1 (cxA (3*i+2) (3*(i+1)+1))
      (fun f => relA (3*i+2) (cxA (3*(i-1)+2) (3*i+2) (cxA (3*i+2) (3*(i+1)) f))) (by omega)
    (StL_CX _ _ (3*i+2) (3*(i+1)+1) rfl rfl (by omega) (by omega) (by omega))
    (MxL_pure_seq cb cb 1 (cxA (3*i+2) (3*(i+1)))
        (fun f => relA (3*i+2) (cxA (3*(i-1)+2) (3*i+2) f)) (by omega)
      (StL_CX _ _ (3*i+2) (3*(i+1)) rfl rfl (by omega) (by omega) (by omega))
      (MxL_pure_seq cb cb 1 (cxA (3*(i-1)+2) (3*i+2)) (relA (3*i+2)) (by omega)
        (StL_CX _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega) (by omega))
        (MxL_release eenv lenv fu _ _ _ _ i cb rfl rfl rfl rfl (by omega) hsd (by omega))
        (Frames_cxA cb (3*(i-1)+2) (3*i+2) (by omega) (by omega))
        (Frames_relA cb (3*i+2) (by omega)))
      (Frames_cxA cb (3*i+2) (3*(i+1)) (by omega) (by omega))
      (Frames_comp cb (cxA (3*(i-1)+2) (3*i+2)) (relA (3*i+2))
        (Frames_cxA cb (3*(i-1)+2) (3*i+2) (by omega) (by omega))
        (Frames_relA cb (3*i+2) (by omega))))
    (Frames_cxA cb (3*i+2) (3*(i+1)+1) (by omega) (by omega))
    (Frames_comp cb (fun f => cxA (3*(i-1)+2) (3*i+2) (cxA (3*i+2) (3*(i+1)) f)) (relA (3*i+2))
      (Frames_comp cb (cxA (3*i+2) (3*(i+1))) (cxA (3*(i-1)+2) (3*i+2))
        (Frames_cxA cb (3*i+2) (3*(i+1)) (by omega) (by omega))
        (Frames_cxA cb (3*(i-1)+2) (3*i+2) (by omega) (by omega)))
      (Frames_relA cb (3*i+2) (by omega)))

theorem MxL_gidneyMeasFirstRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (fu : Nat)
    (cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (cb : Nat)
    (hcb : cbE.eval eenv aenv = cb) (hbnd : 4 < cb) (hd : 4 < dim) (hsd : cb < dim) :
    MxL dim lenv aenv cb 1
      (elabAt genv aenv (fu + 11) eenv (Circ.call "gidneyMeasFirstRev" [cbE] mp))
      vMFirst := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasFirstRev_defines
  show MxL dim lenv aenv cb 1
    (elabAt genv aenv (fu + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" [cbE] mp)) _
  rw [FormalRV.QParam.elab_call_idM genv aenv (fu + 10) eenv hfind [cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hcb, show fu + 10 = fu+8+1+1 from rfl]
  exact MxL_pure_seq cb cb 1 (cxA 2 4) (fun f => relA 2 (cxA 2 3 f)) (by omega)
    (StL_CX _ _ 2 4 rfl rfl (by omega) (by omega) (by omega))
    (MxL_pure_seq cb cb 1 (cxA 2 3) (relA 2) (by omega)
      (StL_CX _ _ 2 3 rfl rfl (by omega) (by omega) (by omega))
      (MxL_release eenv lenv fu _ _ _ _ 0 cb rfl rfl rfl rfl (by omega) hsd (by omega))
      (Frames_cxA cb 2 3 (by omega) (by omega)) (Frames_relA cb 2 (by omega)))
    (Frames_cxA cb 2 4 (by omega) (by omega))
    (Frames_comp cb (cxA 2 3) (relA 2)
      (Frames_cxA cb 2 3 (by omega) (by omega)) (Frames_relA cb 2 (by omega)))

/-! ### §M4. THE INTERIOR LOOP — ASCENDING IN BOTH THE CELL AND THE SLOT -/

/-- **★★★★★★ THE LOOP, AS A MIXTURE.**  Trip `k` of `for 0 ≤ k < n−2` runs cell `j − k` and writes
slot `cb + 1 + k`: the CELL index descends, the SLOT index ASCENDS.  `unrollAsc` peels at the TAIL,
and the tail trip is the one that writes the HIGHEST slot, so the induction runs exactly along
`MxL_seq'`'s "a on the bottom, b on top" shape — with the loop's band base `cb + 1` FIXED across
the whole induction.

⚠⚠ **THIS THEOREM WAS GREEN AND DEAD.**  It used to demand `hcell k : MxL … (cb + (j − k)) 1 …` —
a DESCENDING slot tiling with a base that moves with `k`, and a conclusion over the band
`[cb + 1 + (j − m), …)`.  It compiled, `#verify_clean` accepted it, and every statement in it was
true; but the shipped loop writes slot `cb + 1 + k`, so `cb + (j − k) = cb + 1 + k` holds at ONE
value of `k` and `hcell` was UNSATISFIABLE at the real program for `j ≥ 2`.  The lane proved
nothing, and nothing failed — it surfaced only because `MxL_gidneyMeasReverse`, its consumer, would
not typecheck.  ⇒ the `m ≤ j` hypothesis and the Nat-subtraction gymnastics it guarded are GONE
with the descending tiling; `m ≤ j` survives only where `hcell` needs `k < j`. -/
theorem MxL_revLoop {dim : Nat} {lenv : VarEnv} {aenv : ArrEnv} {g : Nat → Circ}
    (cb j : Nat) (hcbn : 3*j+4 < cb)
    (hcell : ∀ k, k < j → MxL dim lenv aenv (cb + 1 + k) 1 (g k) (vMInt (j - k))) :
    ∀ m, m ≤ j → MxL dim lenv aenv (cb + 1) m
        (FormalRV.QParam.unrollAsc g m) (vRevSeg j m) := by
  intro m
  induction m with
  | zero => intro _; exact MxL_of_StL _ StL_skip
  | succ m ih =>
      intro hm
      rw [FormalRV.QParam.unrollAsc_succ]
      exact MxL_seq' (dim := dim) (lenv := lenv) (aenv := aenv) cb (cb + 1) m 1 (m + 1)
        (vRevSeg j m) (vMInt (j - m)) (by omega) rfl (ih (by omega)) (hcell m (by omega))
        (Frames_vRevSeg cb j (by omega) m) (Frames_vMInt cb (j - m) (by omega))

/-! ### §M5. THE REVERSE SWEEP AND THE WHOLE PROGRAM -/

theorem MxL_gidneyMeasReverse {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (fu : Nat)
    (nE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j cb : Nat)
    (hnE : nE.eval eenv aenv = j + 2) (hcb : cbE.eval eenv aenv = cb)
    (hdim : 3*j+6 ≤ dim) (hcbn : 3*j+6 ≤ cb) (hcbd : cb + (j+2) ≤ dim) :
    MxL dim lenv aenv cb (j+2)
      (elabAt genv aenv (fu + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
      (fun f => vMFirst (vRevSeg j j (vMLast (j+1) f))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show MxL dim lenv aenv cb (j+2)
    (elabAt genv aenv (fu + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp)) _
  rw [FormalRV.QParam.elab_call_idM genv aenv (fu + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show fu + 15 = fu+14+1 from rfl]
  have hloop : MxL dim lenv aenv (cb + 1) j
      (elabAt genv aenv (fu + 13) eenv
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1)) (.var "k")]
            MapExpr.idM))) (vRevSeg j j) := by
    rw [show fu + 13 = fu+12+1 from rfl, FormalRV.QParam.elab_forRange, hnE, hcb]
    show MxL dim lenv aenv (cb + 1) j (FormalRV.QParam.unrollAsc
        (fun k => elabAt genv aenv (fu+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit cb) (.lit 1)) (.var "k")] MapExpr.idM))
        (j + 2 - 2 - 0)) (vRevSeg j j)
    rw [show j + 2 - 2 - 0 = j from by omega]
    -- ★ THE SLOT ASCENDS WITH THE TRIP INDEX AND THE CELL DESCENDS.  Trip `k` is cell `j − k`
    -- writing slot `cb + 1 + k`; the two indices run in OPPOSITE directions and that is the whole
    -- content of "slots are allocated in time order".
    have hcell : ∀ k, k < j → MxL dim lenv aenv (cb + 1 + k) 1
        (elabAt genv aenv (fu+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit cb) (.lit 1)) (.var "k")] MapExpr.idM))
        (vMInt (j - k)) := by
      intro k hk
      refine MxL_gidneyMeasInteriorRev (("k", (0:Nat) + k) :: eenv) lenv fu
        (GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"))
        (GExpr.add (GExpr.add (.lit cb) (.lit 1)) (.var "k")) MapExpr.idM rfl
        (j - k) (cb + 1 + k) ?_ ?_ (by omega) (by omega) (by omega) (by omega)
      · show j + 2 - 2 - (0 + k) = j - k
        omega
      · show cb + 1 + (0 + k) = cb + 1 + k
        omega
    exact MxL_revLoop (dim := dim) (lenv := lenv) (aenv := aenv) (g := _) cb j (by omega)
      hcell j (by omega)
  -- ★ `lastRev` writes the BOTTOM slot `cb` and runs FIRST; `loop ⨾ firstRev` writes the TOP
  -- `j+1` slots and runs SECOND.  That is `MxL_seq'`, not `MxL_seq`.
  refine MxL_seq' (dim := dim) (lenv := lenv) (aenv := aenv) cb cb 1 (j+1) (j+2)
    (vMLast (j+1)) (fun f => vMFirst (vRevSeg j j f)) (by omega) (by omega) ?_ ?_
    (Frames_vMLast cb (j+1) (by omega))
    (Frames_comp cb (vRevSeg j j) vMFirst
      (Frames_vRevSeg cb j (by omega) j) (Frames_vMFirst cb (by omega)))
  · exact MxL_gidneyMeasLastRev eenv lenv (fu+4)
      (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1)) (GExpr.lit (cbE.eval eenv aenv))
      MapExpr.idM rfl (j+1) cb (by rw [hnE]; show j + 2 - 1 = j + 1; omega) hcb
      (by omega) (by omega) (by omega) (by omega)
  · -- ★ `gidneyMeasFirstRev` is handed `cb+n-1`, which the surface parses LEFT-ASSOCIATIVELY as
    -- `(cb+n)-1`; at `n = j+2` that is the TOP slot `cb+1+j`, the last one written in time.
    exact MxL_seq' (dim := dim) (lenv := lenv) (aenv := aenv) cb (cb + 1) j 1 (j+1)
      (vRevSeg j j) vMFirst (by omega) rfl hloop
      (MxL_gidneyMeasFirstRev eenv lenv (fu+2)
        (GExpr.sub (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit (nE.eval eenv aenv))) (.lit 1))
        MapExpr.idM rfl (cb + 1 + j)
        (by rw [hcb, hnE]; show cb + (j + 2) - 1 = cb + 1 + j; omega)
        (by omega) (by omega) (by omega))
      (Frames_vRevSeg cb j (by omega) j) (Frames_vMFirst cb (by omega))

/-- **★★★★★★ THE WHOLE ELABORATE'S DENSITY CHANNEL, IN CLOSED FORM, AT EVERY WIDTH.**  The
measurement-free prefix (`StL_measAdder_prefix`) meets the measured reverse sweep, and the value is
the mixture over the whole record band with the single qubit content `vAll j`. -/
theorem MxL_measAdderProg {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (fu : Nat) (j cb : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2)
    (hcb : (GExpr.mul (GExpr.lit 3) (GExpr.var "n")).eval eenv aenv = cb)
    (hdim : 3*j+6 ≤ dim) (hcbn : 3*j+6 ≤ cb) (hcbd : cb + (j+2) ≤ dim) :
    MxL dim lenv aenv cb (j+2) (elabAt genv aenv (fu + 19) eenv measAdder) (vAll j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show MxL dim lenv aenv cb (j+2) (elabAt genv aenv (fu + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured"
      [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] MapExpr.idM)) _
  rw [FormalRV.QParam.elab_call_idM genv aenv (fu + 18) eenv hfind
        [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] rfl, hparams, hbody,
    show fu + 18 = fu+17+1 from rfl]
  exact MxL_pure_seq cb cb (j+2) (fun f => vLast (j+1) (vFwd j f))
      (fun f => vRev j (vCas (j+2) f)) (by omega)
    (StL_gidneyForward eenv lenv (fu+7) (GExpr.var "n") MapExpr.idM rfl j hn (by omega))
    (MxL_pure_seq cb cb (j+2) (vCas (j+2)) (vRev j) (by omega)
      (StL_finalCxCascade eenv lenv (fu+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn
        (fun k hk => by omega))
      -- ⚠ THE RECORD BASE IS `3·n`, NOT A FREE `cb`.  The program has no `cb` parameter any more,
      -- so `GExpr.var "cb"` would evaluate to `0` under `GExpr.eval`'s unbound-variable rule and
      -- `hcb` would be the FALSE `0 = cb` — the vacuity trap, caught here by the type checker.
      (MxL_gidneyMeasReverse eenv lenv fu (GExpr.var "n")
        (GExpr.mul (GExpr.lit 3) (GExpr.var "n")) MapExpr.idM rfl
        j cb hn hcb hdim hcbn hcbd)
      (Frames_vCas cb (j+2) (by omega))
      (Frames_vRev cb j (by omega)))
    (Frames_comp cb (vFwd j) (vLast (j+1))
      (Frames_vFwd cb j (by omega)) (Frames_vLast cb (j+1) (by omega)))
    (Frames_comp cb (vCas (j+2)) (vRev j)
      (Frames_vCas cb (j+2) (by omega)) (Frames_vRev cb j (by omega)))

/-! ### §S6b. THE REPLACEMENT OBLIGATIONS — **NO LONGER OPEN** -/

/-- **★★★★★★ THE REPLACEMENT FOR `measAdder_lowering_channel`, AND IT IS A THEOREM.**  For every
`dim`, every `env` with `n = j+2`, a separated and contained record band, EVERY lowering `C`, and
every basis input whose record slots start at `0`: the channel carries `|f⟩⟨f|` to the uniform
mixture over `[cb, cb+n)` with the single qubit content `vAll j f`.

⚠ It was a `def … : Prop` marked OPEN until 2026-08-18; what closed it is `MxL` (§M) plus the two
`W` clauses §S6a asked for. -/
theorem measAdder_lowering_channel_mixture (dim : Nat) (env : VarEnv) (j : Nat)
    (hj : nOf env = j + 2) (hdim : 3 * nOf env ≤ dim)
    (hcbn : 3 * nOf env ≤ cbOf env) (hcbd : cbOf env + nOf env ≤ dim)
    (C : BaseCom dim) (hC : lowerProg dim env = some C)
    (f : Nat → Bool) (hf : ∀ i, i < nOf env → f (cbOf env + i) = false) :
    c_eval C (pureOf dim f) = bandMix dim (cbOf env) (nOf env) (vAll j f) := by
  obtain ⟨C', hC', hv⟩ := MxL_measAdderProg (dim := dim) (aenv := []) env env 5 j (cbOf env)
    hj rfl (by rw [hj] at hdim; omega) (by rw [hj] at hcbn; omega)
    (by rw [hj] at hcbd; exact hcbd)
  have h1 : lowerProg dim env = some C' := hC'
  rw [h1] at hC
  rw [← Option.some.inj hC, hj]
  exact hv f (fun i hi => hf i (by omega))

/-- **THE REMAINING OBLIGATION, WITH NO QUANTUM MECHANICS IN IT.**  A statement about the bit
function `vAll` alone: `Circ`, `BaseCom`, `c_eval`, `pureOf` and `dim` have all been discharged. -/
def measAdder_classical_S (j : Nat) : Prop :=
  ∀ (a b : Nat) (f : Nat -> Bool), a < 2^(j+2) -> b < 2^(j+2) ->
    (∀ i, i < j+2 -> f (3*i) = a.testBit i) ->
    (∀ i, i < j+2 -> f (3*i+1) = b.testBit i) ->
    (∀ i, i < j+2 -> f (3*i+2) = false) ->
      FormalRV.BQAlgo.gidney_target_val (j+2) (vAll j f) = (a + b) % 2^(j+2)
      ∧ FormalRV.BQAlgo.gidney_read_val (j+2) (vAll j f) = a
      ∧ ∀ k, 3*(j+2) <= k -> vAll j f k = f k

/-! ### §S6c. ★★★ `measAdder_hS_of_classical` IS BACK, ON THE MIXTURE `S`

It was REMOVED on 2026-08-17 because its quantum half (`measAdder_lowering_channel`, a
`pureOf → pureOf` claim) is refuted by §X4, and keeping it would have let a downstream lane derive
a FALSE conclusion from a TRUE premise.  ⇒ it is restored here against the RESTATED `measAdder_S`
(`MeasAdder.lean` §2), whose first conjunct is the mixture; `measAdder_classical_S` is UNCHANGED,
because it always was the qubit half — exactly the `vAll j f` sitting inside `bandMix`. -/

/-- **★★★★★★ `hS` IS AGAIN A CLASSICAL STATEMENT.**  Every quantum step of `measAdder_S` — the
lowering, the `n`-fold X-basis measurement, the conditional phase fixups, and now the MIXTURE the
`n` recorded outcomes produce — is discharged here; what is left is arithmetic on `Nat → Bool`. -/
theorem measAdder_hS_of_classical (hcl : ∀ j, measAdder_classical_S j) :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C := by
  intro dim env hw C hC a b f henc
  obtain ⟨ha, hb, hread, htgt, hcar, hrec⟩ := henc
  -- ⚠ 2026-08-20: THROUGH `.mp` — `W` is the parse of `MeasAdder.prog`'s `requires` line, and its
  -- hypotheses come out spelled `GExpr.eval (("dim", dim) :: env) …`, which `omega` and
  -- `measAdder_lowering_channel_mixture` do not match syntactically.
  obtain ⟨hn2, hband, hcont⟩ := (measAdder_W_eq dim env).mp hw
  have hsep : 3 * nOf env ≤ cbOf env := measAdder_recSep env
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  refine ⟨vAll j f,
    measAdder_lowering_channel_mixture dim env j hj hband hsep hcont C hC f hrec, ?_⟩
  have hcl' := hcl j a b f (by rw [hj] at ha; exact ha) (by rw [hj] at hb; exact hb)
    (fun i hi => hread i (by omega)) (fun i hi => htgt i (by omega))
    (fun i hi => hcar i (by omega))
  rw [hj]
  exact hcl'

/-! ## §S7. THE HANDOFF — `vAll` MEETS `FormalRV.BQAlgo`'s PROVED CHAIN

The forward pass, the last-bit step and the final-CX cascade of the MEASURED program are, ON THE
NOSE, the three `FormalRV.BQAlgo` post-state functions that `Gidney.post_full_reverse_invariant_holds`
and `Gidney.post_forward_final_cx_invariant_holds` are stated about — `rfl`, not a transcription.
⇒ `measAdder_classical_S` is now exactly one weld away from a proved theorem: that the MEASURED
reverse sweep (`vMFirst ∘ vRevSeg j j ∘ vMLast (j+1)`) agrees with the UNITARY one
(`gidney_full_reverse_post_state (j+2)`) on the entry state.  They differ in exactly `n` places —
each `CCX(read i, target i, carry i)` uncompute versus `carry i := false` — and agree iff the
carry-clearance invariant holds at each fire point. -/

theorem vFirst_eq : vFirst = FormalRV.BQAlgo.gidney_first_bit_post_state := rfl

theorem vInt_eq (i : Nat) : vInt i = FormalRV.BQAlgo.gidney_bit_step_faithful_post_state i := rfl

theorem vLast_eq (i : Nat) : vLast i = FormalRV.BQAlgo.gidney_last_bit_post_state i := rfl

theorem vCas_eq : ∀ n : Nat, vCas n = FormalRV.BQAlgo.gidney_final_cx_cascade_post_state n := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih => funext f; show cxA (3*m) (3*m+1) (vCas m f) = _; rw [ih]; rfl

theorem vFwd_eq : ∀ j : Nat, vFwd j = FormalRV.BQAlgo.gidney_propagation_post_state (j+1) := by
  intro j
  induction j with
  | zero => exact vFirst_eq
  | succ m ih =>
      funext f
      show vInt (m+1) (vFwd m f) = _
      rw [ih, vInt_eq]
      rfl

theorem measAdder_entry_state (j : Nat) (f : Nat → Bool) :
    vCas (j+2) (vLast (j+1) (vFwd j f))
      = FormalRV.BQAlgo.gidney_final_cx_cascade_post_state (j+2)
          (FormalRV.BQAlgo.gidney_forward_faithful_full_post_state (j+2) f) := by
  rw [vCas_eq, vFwd_eq, vLast_eq]
  rfl

/-- **★★★★★ THE HANDOFF.**  `vAll` IS the measured reverse sweep applied to exactly the state
`Gidney.post_forward_final_cx_invariant_holds` characterises. -/
theorem vAll_is_measured_reverse_of_the_invariant_state (j : Nat) (f : Nat → Bool) :
    vAll j f
      = vMFirst (vRevSeg j j (vMLast (j+1)
          (FormalRV.BQAlgo.gidney_final_cx_cascade_post_state (j+2)
            (FormalRV.BQAlgo.gidney_forward_faithful_full_post_state (j+2) f)))) := by
  show vMFirst (vRevSeg j j (vMLast (j+1) (vCas (j+2) (vLast (j+1) (vFwd j f))))) = _
  rw [measAdder_entry_state]

/-! ## §V. THE VERIFIER GATE

⚠ `StL_release`, `StL_measAdderProg`, `measAdder_lowering_channel` and `measAdder_hS_of_classical`
are NO LONGER GATED because they no longer exist: §X4/§S2b refute the first and the other three were
built from it.  Replacing a gated theorem by a gated `def : Prop` would pass VACUOUSLY, so the gate
below lists only what is PROVED. -/

#print axioms mxInto_chan_mixture
#print axioms mxInto_output_not_pureOf
#print axioms StL_release_refuted
#print axioms StL_measAdder_prefix
#verify_clean FormalRV.QParamSpec.MeasAdder.mxRzCell_channel_pureOf_gen
#verify_clean FormalRV.QParamSpec.MeasAdder.maFix_fixes_smul_pureOf
#verify_clean FormalRV.QParamSpec.MeasAdder.mxInto_chan_mixture
#verify_clean FormalRV.QParamSpec.MeasAdder.mxInto_output_not_pureOf
#verify_clean FormalRV.QParamSpec.MeasAdder.release_channel
#verify_clean FormalRV.QParamSpec.MeasAdder.StL_release_refuted
#verify_clean FormalRV.QParamSpec.MeasAdder.StL_measAdder_prefix
#verify_clean FormalRV.QParamSpec.MeasAdder.bandMix_one_is_the_release
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_record_band_is_disjoint_at_env2
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_Encodes_record_and_read_are_different_wires
-- ★★★★★★ the mixture ledger and the composition it closes
#print axioms MxL_push
#print axioms MxL_seq
#print axioms MxL_measAdderProg
#print axioms measAdder_lowering_channel_mixture
#print axioms measAdder_hS_of_classical
#verify_clean FormalRV.QParamSpec.MeasAdder.Frames_fixes
#verify_clean FormalRV.QParamSpec.MeasAdder.Frames_vAll
#verify_clean FormalRV.QParamSpec.MeasAdder.MxL_push
#verify_clean FormalRV.QParamSpec.MeasAdder.MxL_seq
-- ★★★★★★ the ASCENDING pair — the rules the shipped program actually instantiates.  `MxL_seq` is
-- kept above only because its conclusion is the same one; its hypotheses are unsatisfiable at
-- `gidneyMeasReverse` since the 2026-08-19 time-order slot allocation.
#verify_clean FormalRV.QParamSpec.MeasAdder.MxL_push'
#verify_clean FormalRV.QParamSpec.MeasAdder.MxL_seq'
#verify_clean FormalRV.QParamSpec.MeasAdder.MxL_release
#verify_clean FormalRV.QParamSpec.MeasAdder.MxL_gidneyMeasLastRev
#verify_clean FormalRV.QParamSpec.MeasAdder.MxL_gidneyMeasInteriorRev
#verify_clean FormalRV.QParamSpec.MeasAdder.MxL_gidneyMeasFirstRev
#verify_clean FormalRV.QParamSpec.MeasAdder.MxL_revLoop
#verify_clean FormalRV.QParamSpec.MeasAdder.MxL_gidneyMeasReverse
#verify_clean FormalRV.QParamSpec.MeasAdder.MxL_measAdderProg
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_lowering_channel_mixture
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_hS_of_classical
#print axioms vAll_is_measured_reverse_of_the_invariant_state
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_entry_state
#verify_clean FormalRV.QParamSpec.MeasAdder.vAll_is_measured_reverse_of_the_invariant_state

end FormalRV.QParamSpec.MeasAdder
