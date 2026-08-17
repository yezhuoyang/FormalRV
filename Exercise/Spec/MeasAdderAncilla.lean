/-
  Exercise.Spec.MeasAdderAncilla — ★★★★★★ **`measAdder_A2` IS DISCHARGED, AND WITH IT
  `measAdder_A`.  `measAdderSpecProved : GadgetSpec` IS AN INHABITED RECORD — MeasAdder is 10/10.**

  `A1` (`MeasAdderClassical`) was the per-branch half.  `A2` is the OUTCOME-AVERAGED half — the
  channel clause, `∀ ρ : DensityMat dim`, with NO precondition on `ρ` at all:

    `∀ i < n,  proj (carry_idx i) dim true * c_eval C ρ * (proj (carry_idx i) dim true)ᴴ = 0`

  and it does NOT follow from `A1` (basis inputs only) nor from `vAll_clears_carries` (the value
  column).  It is proved here in two independent halves.

  ★★ HALF ONE — THE RELEASE CELL *CREATES* THE ZERO, ∀ ρ (§0–§3).
  The X-basis release is `mxRzCell c P = H c ⨾ (measure c c ⨾ cif c (P ⨾ X c))`, so its lowering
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
     at every `W`-admitted point (reusing `StL_measAdderProg`), so the implication is never
     discharged against `none`.  Without that control the clause would be refusal-satisfiable.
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
open Exercise.Spec.Grover (ZeroAt)
open Exercise.Spec.GroverAncilla (PZ KZ pz_cskip pz_useq pz_embedU pz_meas
  lower_seq_inv lower_cif_inv kz_skip kz_seq kz_unrollAsc kz_X kz_H kz_CX kz_measure kz_cif)
open Exercise.Spec.MeasAdder (genv maFix maFix_toBaseCom release_elab_eq)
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

/-! ## §2. THE CLEARING PREDICATE -/

/-- `c` drives wire `q` to `|0⟩` FROM EVERY input state — the `A2` shape, at the circuit level. -/
def CZc (dim q : Nat) (aenv : ArrEnv) (lenv : VarEnv) (c : Circ) : Prop :=
  ∀ C : BaseCom dim, c.toBaseCom aenv dim lenv 0 = some C →
    ∀ ρ : DensityMat dim, ZeroAt dim q (c_eval C ρ)

theorem cz_seq_right {dim q : Nat} {aenv : ArrEnv} {lenv : VarEnv} {a b : Circ}
    (hb : CZc dim q aenv lenv b) : CZc dim q aenv lenv (a ⨾ b) := by
  intro C hC ρ
  obtain ⟨Ca, Cb, _, hB, rfl⟩ := lower_seq_inv aenv hC
  exact hb Cb hB _

theorem cz_seq_left {dim q : Nat} {aenv : ArrEnv} {lenv : VarEnv} {a b : Circ}
    (ha : CZc dim q aenv lenv a) (hb : KZ dim q aenv lenv 0 b) : CZc dim q aenv lenv (a ⨾ b) := by
  intro C hC ρ
  obtain ⟨Ca, Cb, hA, hB, rfl⟩ := lower_seq_inv aenv hC
  exact hb Cb hB _ (ha Ca hA ρ)

theorem cz_unrollAsc {dim q : Nat} {aenv : ArrEnv} {lenv : VarEnv} {g : Nat → Circ} :
    ∀ (m k0 : Nat), k0 < m → CZc dim q aenv lenv (g k0) →
      (∀ k, k0 < k → k < m → KZ dim q aenv lenv 0 (g k)) →
        CZc dim q aenv lenv (FormalRV.Lang.unrollAsc g m) := by
  intro m
  induction m with
  | zero => intro k0 hk0 _ _; exact absurd hk0 (by omega)
  | succ m ih =>
      intro k0 hk0 hcz hkz
      rw [FormalRV.Lang.unrollAsc_succ]
      rcases Nat.lt_or_ge k0 m with h | h
      · exact cz_seq_left (ih k0 h hcz (fun k h1 h2 => hkz k h1 (by omega)))
          (hkz m h (by omega))
      · have : k0 = m := by omega
        subst this
        exact cz_seq_right hcz

/-! ## §3. THE RELEASE CELL, BOTH WAYS -/

theorem mxRzCell_maFix_toBaseCom (dim : Nat) (aenv : ArrEnv) (lenv : VarEnv) (qc qr qt : Nat) :
    (mxRzCell (GExpr.lit qc) (maFix (GExpr.lit qr) (GExpr.lit qt))).toBaseCom aenv dim lenv 0
      = some (Com.useq (Com.embedU (BaseUCom.H qc))
          (Com.useq (Com.meas qc Com.cskip Com.cskip)
            (Com.meas qc
              (Com.useq
                (Com.useq (Com.embedU (BaseUCom.X qt))
                  (Com.useq
                    (Com.embedU (BaseUCom.controlled_Rz qr qt
                      (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                    (Com.embedU (BaseUCom.X qt))))
                (Com.embedU (BaseUCom.X qc)))
              Com.cskip))) := by
  have h : (mxRzCell (GExpr.lit qc) (maFix (GExpr.lit qr) (GExpr.lit qt))).toBaseCom aenv dim lenv 0
      = some (Com.useq (Com.embedU (BaseUCom.H (0 + qc)))
          (Com.useq (Com.meas (0 + qc) Com.cskip Com.cskip)
            (Com.meas (0 + qc)
              (Com.useq
                (Com.useq (Com.embedU (BaseUCom.X (0 + qt)))
                  (Com.useq
                    (Com.embedU (BaseUCom.controlled_Rz (0 + qr) (0 + qt)
                      (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                    (Com.embedU (BaseUCom.X (0 + qt)))))
                (Com.embedU (BaseUCom.X (0 + qc))))
              Com.cskip))) := rfl
  simpa only [Nat.zero_add] using h

/-- ★★★★★ **THE RELEASE OF CARRY `i` CLEARS CARRY `i`, ∀ ρ.** -/
theorem cz_release_cell (dim : Nat) (aenv : ArrEnv) (lenv : VarEnv) (i : Nat) :
    CZc dim (3*i+2) aenv lenv
      (mxRzCell (GExpr.lit (3*i+2)) (maFix (GExpr.lit (3*i)) (GExpr.lit (3*i+1)))) := by
  intro C hC ρ
  rw [mxRzCell_maFix_toBaseCom dim aenv lenv (3*i+2) (3*i) (3*i+1)] at hC
  cases Option.some.inj hC
  show ZeroAt dim (3*i+2) (c_eval (Com.meas (3*i+2) _ Com.cskip) _)
  refine zeroAt_meas_fix_X dim (3*i+2) _ (fun σ hσ => ?_) _
  refine oneAt_maFix dim aenv lenv 0 (3*i+2) (GExpr.lit (3*i)) (GExpr.lit (3*i+1))
    (by show 3*i+2 ≠ 0 + (3*i); omega) (by show 3*i+2 ≠ 0 + (3*i+1); omega)
    _ ?_ σ hσ
  rw [maFix_toBaseCom dim aenv lenv 0 (GExpr.lit (3*i)) (GExpr.lit (3*i+1))]
  simp only [Nat.zero_add]
  rfl

/-- The same cell, at a FOREIGN wire: it preserves `ZeroAt`. -/
theorem kz_release_cell (dim q : Nat) (aenv : ArrEnv) (lenv : VarEnv) (qc qr qt : Nat)
    (hc : q ≠ qc) (hr : q ≠ qr) (ht : q ≠ qt) :
    KZ dim q aenv lenv 0 (mxRzCell (GExpr.lit qc) (maFix (GExpr.lit qr) (GExpr.lit qt))) := by
  intro C hC
  rw [mxRzCell_maFix_toBaseCom dim aenv lenv qc qr qt] at hC
  cases Option.some.inj hC
  refine pz_useq (pz_embedU (BaseUCom.H qc) hc)
    (pz_useq (pz_meas hc (pz_cskip dim q) (pz_cskip dim q)) ?_)
  refine pz_meas (m := qc) hc ?_ (pz_cskip dim q)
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

theorem cz_release {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (r t c : GExpr) (i : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) :
    CZc dim (3*i+2) aenv lenv (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c c ⨾ Circ.cif c
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t)) ⨾ Circ.X c)))) := by
  rw [release_elab_eq eenv f r t c, hr, ht, hc]
  exact cz_release_cell dim aenv lenv i

theorem kz_release {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (r t c : GExpr) (i : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2)
    (h0 : q ≠ 3*i) (h1 : q ≠ 3*i+1) (h2 : q ≠ 3*i+2) :
    KZ dim q aenv lenv 0 (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c c ⨾ Circ.cif c
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t)) ⨾ Circ.X c)))) := by
  rw [release_elab_eq eenv f r t c, hr, ht, hc]
  exact kz_release_cell dim q aenv lenv (3*i+2) (3*i) (3*i+1) h2 h0 h1

/-! ## §5. THE PER-GADGET LEDGER -/

theorem cz_gidneyMeasFirstRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (mp : MapExpr) (hm : mp.isId = true) :
    CZc dim 2 aenv lenv
      (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args mp)) := by
  obtain ⟨d, hfind, _, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasFirstRev_defines
  show CZc dim 2 aenv lenv
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" args mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  exact cz_seq_right (cz_seq_right (cz_release eenv lenv f _ _ _ 0 rfl rfl rfl))

theorem kz_gidneyMeasFirstRev {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (mp : MapExpr) (hm : mp.isId = true) (hq : 4 < q) :
    KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args mp)) := by
  obtain ⟨d, hfind, _, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasFirstRev_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" args mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  exact kz_seq (kzCX aenv lenv _ _ 2 4 rfl rfl (by omega) (by omega))
    (kz_seq (kzCX aenv lenv _ _ 2 3 rfl rfl (by omega) (by omega))
      (kz_release eenv lenv f _ _ _ 0 rfl rfl rfl (by omega) (by omega) (by omega)))

theorem cz_gidneyMeasInteriorRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) :
    CZc dim (3*i+2) aenv lenv
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasInteriorRev_defines
  show CZc dim (3*i+2) aenv lenv
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 11 = f+8+1+1+1 from rfl]
  exact cz_seq_right (cz_seq_right (cz_seq_right (cz_release eenv lenv f _ _ _ i rfl rfl rfl)))

theorem kz_gidneyMeasInteriorRev {dim q : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) (hq : 3*i+4 < q) :
    KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasInteriorRev_defines
  show KZ dim q aenv lenv 0
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 11 = f+8+1+1+1 from rfl]
  exact kz_seq (kzCX aenv lenv _ _ (3*i+2) (3*(i+1)+1) rfl rfl (by omega) (by omega))
    (kz_seq (kzCX aenv lenv _ _ (3*i+2) (3*(i+1)) rfl rfl (by omega) (by omega))
      (kz_seq (kzCX aenv lenv _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega))
        (kz_release eenv lenv f _ _ _ i rfl rfl rfl (by omega) (by omega) (by omega))))

theorem cz_gidneyMeasLastRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) :
    CZc dim (3*i+2) aenv lenv
      (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasLastRev_defines
  show CZc dim (3*i+2) aenv lenv
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 9 = f+8+1 from rfl]
  exact cz_seq_right (cz_release eenv lenv f _ _ _ i rfl rfl rfl)

/-! ## §6. THE REVERSE SWEEP, AT EVERY CARRY -/

theorem cz_gidneyMeasReverse {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j : Nat)
    (hnE : nE.eval eenv aenv = j + 2) (i : Nat) (hi : i < j + 2) :
    CZc dim (3*i+2) aenv lenv
      (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyMeasReverse_defines
  have hloopKZ : ∀ q : Nat, 3*j+4 < q → KZ dim q aenv lenv 0
      (elabAt genv aenv (f + 13) eenv
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))) := by
    intro q hq
    rw [show f + 13 = f+12+1 from rfl, FormalRV.Lang.elab_forRange, hnE]
    show KZ dim q aenv lenv 0 (FormalRV.Lang.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))
        (j + 2 - 2 - 0))
    rw [show j + 2 - 2 - 0 = j from by omega]
    refine kz_unrollAsc _ (fun k hk => ?_)
    refine kz_gidneyMeasInteriorRev _ lenv f _ _ _ rfl (j - k) ?_ (by omega)
    show j + 2 - 2 - (0 + k) = j - k
    omega
  have hloopCZ : ∀ i' : Nat, 1 ≤ i' → i' ≤ j → CZc dim (3*i'+2) aenv lenv
      (elabAt genv aenv (f + 13) eenv
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))) := by
    intro i' h1 h2
    rw [show f + 13 = f+12+1 from rfl, FormalRV.Lang.elab_forRange, hnE]
    show CZc dim (3*i'+2) aenv lenv (FormalRV.Lang.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))
        (j + 2 - 2 - 0))
    rw [show j + 2 - 2 - 0 = j from by omega]
    refine cz_unrollAsc j (j - i') (by omega) ?_ (fun k hk1 hk2 => ?_)
    · refine cz_gidneyMeasInteriorRev _ lenv f _ _ _ rfl i' ?_
      show j + 2 - 2 - (0 + (j - i')) = i'
      omega
    · refine kz_gidneyMeasInteriorRev _ lenv f _ _ _ rfl (j - k) ?_ (by omega)
      show j + 2 - 2 - (0 + k) = j - k
      omega
  show CZc dim (3*i+2) aenv lenv
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  rcases Nat.lt_or_ge i (j+1) with hlt | hge
  · refine cz_seq_right ?_
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact cz_seq_right (cz_gidneyMeasFirstRev eenv lenv (f+2) _ _ rfl)
    · exact cz_seq_left (hloopCZ i hpos (by omega))
        (kz_gidneyMeasFirstRev eenv lenv (f+2) _ _ rfl (by omega))
  · have hij : i = j + 1 := by omega
    subst hij
    refine cz_seq_left (cz_gidneyMeasLastRev eenv lenv (f+4) _ _ _ rfl (j+1) ?_)
      (kz_seq (hloopKZ _ (by omega)) (kz_gidneyMeasFirstRev eenv lenv (f+2) _ _ rfl (by omega)))
    show nE.eval eenv aenv - 1 = j + 1
    omega

/-! ## §7. THE WHOLE PROGRAM -/

theorem cz_measAdderProg {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2) (i : Nat) (hi : i < j + 2) :
    CZc dim (3*i+2) aenv lenv
      (elabAt genv aenv (f + 19) eenv Exercise.Programs.measAdder) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := Exercise.Spec.MeasAdder.gidneyAddMeasured_defines
  show CZc dim (3*i+2) aenv lenv (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.var "cb"] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact cz_seq_right (cz_seq_right
    (cz_gidneyMeasReverse eenv lenv f (GExpr.var "n") (GExpr.var "cb") MapExpr.idM rfl j hn i hi))


/-! ## §8. ★★★★★★ `A2`, `A`, AND THE INHABITED RECORD -/

open FormalRV.BQAlgo (carry_idx)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open Exercise.Spec.MeasAdder (measAdder_W measAdder_A nOf lowerProg measAdder_A1_holds
  measAdderSpec_nineSlotsFilled measAdder_A2_gives_zero_born_probability StL_measAdderProg)

/-- **★★★★★★ `A2`, DISCHARGED.**  ∀ `dim`, ∀ `env` admitted by `W`, ∀ lowering `C`, ∀ `ρ` — with NO
precondition on `ρ` — and ∀ carry `i < n`: the outcome-`1` component of carry `i` has zero weight. -/
theorem measAdder_A2_holds (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (C : BaseCom dim) (hC : lowerProg dim env = some C) :
    ∀ (ρ : DensityMat dim) (i : Nat), i < nOf env →
      proj (carry_idx i) dim true * c_eval C ρ * (proj (carry_idx i) dim true)ᴴ = 0 := by
  intro ρ i hi
  obtain ⟨hn2, _⟩ := hw
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  have hcz : CZc dim (3*i+2) [] env
      (elabAt genv [] (5 + 19) env Exercise.Programs.measAdder) :=
    cz_measAdderProg (dim := dim) (aenv := []) env env 5 j hj i (by omega)
  exact a2_of_zeroAt dim (carry_idx i) _ (hcz C hC ρ)

/-- **★★★★★★ `measAdder_A`.**  `A1` (`MeasAdderClassical`) ∧ `A2` (above). -/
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
Reuses `MeasAdderState`'s own walk; no new elaboration. -/
theorem measAdder_A_premise_is_satisfiable (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env) :
    ∃ C : BaseCom dim, lowerProg dim env = some C := by
  obtain ⟨hn2, hband⟩ := hw
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  obtain ⟨C, hC, _⟩ := StL_measAdderProg (dim := dim) (aenv := []) env env 5 j hj
    (by rw [hj] at hband; omega)
  exact ⟨C, hC⟩

/-- ★ CONTROL 2.  `A2` has the physical reading it claims, at EVERY carry and EVERY input state:
the Born probability of reading `1` on carry `i` is exactly `0` (`CircBornRail.outcomeProb`, the
repo's own definition).  This is `measAdder_A2_gives_zero_born_probability` fed by `A2`. -/
theorem measAdder_A2_zero_born_at_every_carry (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (C : BaseCom dim) (hC : lowerProg dim env = some C) (ρ : DensityMat dim) (i : Nat)
    (hi : i < nOf env) :
    outcomeProb dim (c_eval C ρ) (carry_idx i) true = 0 :=
  measAdder_A2_gives_zero_born_probability (carry_idx i) (c_eval C ρ)
    (measAdder_A2_holds dim env hw C hC ρ i hi)


/-! ## §V. THE VERIFIER GATE -/

#print axioms zeroAt_meas_fix_X
#print axioms cz_release_cell
#print axioms cz_measAdderProg
#print axioms measAdder_A2_holds
#print axioms measAdder_A_holds

end Exercise.Spec.MeasAdderAncilla

#verify_clean Exercise.Spec.MeasAdderAncilla.zeroAt_meas_fix_X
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
#verify_clean Exercise.Spec.MeasAdderAncilla.measAdder_A2_zero_born_at_every_carry
