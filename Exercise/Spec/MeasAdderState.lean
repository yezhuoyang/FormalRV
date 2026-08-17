/-
  Exercise.Spec.MeasAdderState — ★★★★★★ **THE QUANTUM HALF OF `hS` IS CLOSED.**

  `measAdder_hS_of_classical` reduces `hS` — the last hard obligation of the MeasAdder record —
  to `measAdder_classical_S`, a statement about a BIT FUNCTION with no `Circ`, no `BaseCom`, no
  `c_eval`, no `pureOf` and no `dim` in it.  Everything quantum is discharged here:

    L0  the lowering        `StL_measAdderProg` — `elabProg` lowers, ∀ `n ≥ 2`, ∀ `dim ≥ 3n`,
                            by the SAME `unrollAsc` peeling `MeasAdderSpace` §W3 uses for
                            `Circ.wires`, redone on `Circ.toBaseCom`.
    L1  the straight line   `StL_CX` / `StL_CCX` — `c_eval_embedU_pureOf` + the Core basis-action
                            lemmas.
    L2  the measured rail   `StL_release` — the `n` X-basis releases.  Each one maps `|f⟩⟨f|` to
                            `|f[carry := 0]⟩⟨…|` UNCONDITIONALLY: the two measurement outcomes
                            carry the SAME basis label, so the mixture is pure.
    L3  the read-off        `measAdder_lowering_channel` — `S`'s first conjunct, with the witness
                            `g = vAll j f` NAMED rather than existentially hidden.

  ★★ THE ONE PIECE THE TREE DID NOT ALREADY HAVE, AND WHY.
  `CircMzFragment.mxRzCell_channel_pureOf` proves exactly this release cell's channel — but only
  when the classical fixup is SYNTACTICALLY diagonal (`dPhase P`).  MeasAdder's fixup is
  `X t ⨾ CZ r t ⨾ X t`, which `dPhase` REFUSES (it has no `.X` arm), so the shipped theorem does
  not apply.  §X1 restates the cell at the only property its proof consumes — that the fixup fixes
  a scalar multiple of a basis state — and §X2 discharges that for the `X ; CZ ; X` sandwich: the
  two `X`s cancel as a PERMUTATION and the controlled phase between them is diagonal.
  ⇒ No `FormalRV/` file is edited.  The generalisation lives here.

  ★★ THE FIXUP IS PAPER-FAITHFUL, AND THAT IS NOT OBVIOUS.  `X t ; CZ r t ; X t` is a NEGATED-input
  CZ — phase `(−1)^{read ∧ ¬target}`, NOT Gidney's textbook `(−1)^{read ∧ target}`.  It is the
  right one here: `FormalRV/Shor/MeasuredAdderCarryPhys.lean`'s header records that in the
  POST-FINAL-CX ordering the measured carry holds `read_i ∧ ¬target_i` at fire time
  (counterexample to the plain form: `a=1, b=0, c=0`).  So the program is correct and this file
  does not need to touch it.  ⚠ Nothing in `hS` depends on WHICH diagonal it is — on the `pureOf`
  column every diagonal is invisible — so this note is provenance, not a load-bearing step.

  ⚠ WHAT REMAINS, EXACTLY.  `measAdder_classical_S j`: that the composite bit function `vAll j`
  — which §S3 gives in closed form, one clause per wire list of `MeasAdderSpace` §W1 — satisfies
  the three value clauses.  `vAll` differs from `FormalRV.BQAlgo`'s PROVED chain
  (`Gidney.post_full_reverse_invariant_holds`) in exactly `n` places: each uncompute
  `CCX(read i, target i, carry i)` is replaced by `carry i := false`.  The two agree iff the
  carry-clearance invariant `carry i = read i ∧ target i` holds at each fire point — which is the
  content of `FormalRV/Shor/MeasuredAdderCarryPhys.lean` §B, on a different carrier.  That weld is
  the remaining work and it is PURELY CLASSICAL.
-/
import Exercise.Spec.MeasAdderSpace
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment
import FormalRV.Arithmetic.RippleCarryAdder.RippleCarryAdderPostStates
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000

-- ⚠ A `theorem SENTINEL : (1:Nat) = 2 := rfl` sat here for every verification run of this
-- file and ERRORED every time; it is removed only so the shipped file is EXIT=0.

namespace Exercise.Spec.MeasAdder

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Lang (elabAt)
open Exercise.Programs (measAdder)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf c_eval_embedU_pureOf)
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge

/-! ## §X1. THE X-BASIS RELEASE AT AN ABSTRACT FIXUP -/

theorem mxRzCell_channel_pureOf_gen (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (q : GExpr) (P : Circ)
    (hq : off + q.eval env aenv < dim)
    (Pc : BaseCom dim) (hPc : P.toBaseCom aenv dim env off = some Pc)
    (hPfix : ∀ (z : ℂ) (g : Nat → Bool), c_eval Pc (z • pureOf dim g) = z • pureOf dim g) :
    ∃ C : BaseCom dim, (mxRzCell q P).toBaseCom aenv dim env off = some C
        ∧ ∀ f : Nat → Bool,
            c_eval C (pureOf dim f) = pureOf dim (update f (off + q.eval env aenv) false) := by
  refine ⟨Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
    (Com.useq (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip)
      (Com.meas (off + q.eval env aenv)
        (Com.useq Pc (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip)),
    ?_, fun f => ?_⟩
  · simp only [mxRzCell, Circ.toBaseCom, hPc]
  · have hswap := meas_body_swap dim (off + q.eval env aenv) Pc
      (Com.embedU (BaseUCom.X (off + q.eval env aenv)))
      (c_eval (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip)
        (c_eval (Com.embedU (BaseUCom.H (off + q.eval env aenv) : BaseUCom dim)) (pureOf dim f)))
      (by rw [mxOnBranch dim (off + q.eval env aenv) hq f]; exact hPfix _ _)
    show c_eval (Com.meas (off + q.eval env aenv)
        (Com.useq Pc (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip)
      (c_eval (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip)
        (c_eval (Com.embedU (BaseUCom.H (off + q.eval env aenv) : BaseUCom dim))
          (pureOf dim f))) = _
    rw [hswap]
    obtain ⟨M, hM, hMv⟩ := mxCell_channel_pureOf dim aenv env off q hq f
    rw [mxCell_toBaseCom dim aenv env off q] at hM
    rw [← Option.some.inj hM] at hMv
    exact hMv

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

/-- ★ **`StL` IS AN INSTANCE OF THE ONE TRAVERSAL** (`Exercise/Core/Ledger.lean`) — the
    ENDOMORPHISM ledger on basis-state maps.  `mul` is diagonal-order composition, matching the
    order `c_eval` applies a `⨾`; `one` is the identity map, and its LEFT-unit law is `rfl` by
    eta.  This is the SEMANTIC column's instance: the carrier is a state map, not a count. -/
def stLLedger (dim : Nat) (lenv : VarEnv) (aenv : ArrEnv) :
    Exercise.Core.Ledger ((Nat → Bool) → (Nat → Bool)) :=
  Exercise.Core.Ledger.ofEndo (StL dim lenv aenv) StL_skip (fun ha hb => StL_seq ha hb)

private theorem sl_elab_ite_pos {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (p : GPred) (a b : Circ) (hp : p.eval eenv aenv = true)
    {F : (Nat → Bool) → (Nat → Bool)}
    (ha : StL dim lenv aenv (elabAt genv aenv f eenv a) F) :
    StL dim lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) F :=
  Exercise.Core.Ledger.elab_ite_pos (Q := fun c => StL dim lenv aenv c F)
    genv aenv f eenv a b hp ha

private theorem sl_elab_ite_neg {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (p : GPred) (a b : Circ) (hp : p.eval eenv aenv = false)
    {F : (Nat → Bool) → (Nat → Bool)}
    (hbb : StL dim lenv aenv (elabAt genv aenv f eenv b) F) :
    StL dim lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) F :=
  Exercise.Core.Ledger.elab_ite_neg (Q := fun c => StL dim lenv aenv c F)
    genv aenv f eenv a b hp hbb

theorem StL_unrollAsc (dim : Nat) (lenv : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (F : Nat → (Nat → Bool) → (Nat → Bool))
    (G : Nat → (Nat → Bool) → (Nat → Bool))
    (h0 : G 0 = fun f => f) (hs : ∀ m, G (m+1) = fun f => F m (G m f)) :
    ∀ m, (∀ k, k < m → StL dim lenv aenv (g k) (F k)) →
      StL dim lenv aenv (FormalRV.Lang.unrollAsc g m) (G m) :=
  (stLLedger dim lenv aenv).unrollAsc F G h0 hs

theorem StL_unrollAsc_head_rest (dim : Nat) (lenv : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (F0 : (Nat → Bool) → (Nat → Bool)) (F : Nat → (Nat → Bool) → (Nat → Bool))
    (G : Nat → (Nat → Bool) → (Nat → Bool))
    (hG0 : G 0 = F0) (hGs : ∀ m, G (m+1) = fun f => F m (G m f)) :
    ∀ m, StL dim lenv aenv (g 0) F0 → (∀ k, k < m → StL dim lenv aenv (g (k+1)) (F k)) →
      StL dim lenv aenv (FormalRV.Lang.unrollAsc g (m+1)) (G m) :=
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

theorem StL_release_raw {dim : Nat} {lenv : VarEnv} {aenv : ArrEnv} (i : Nat) (hd : 3*i+2 < dim) :
    StL dim lenv aenv (mxRzCell (GExpr.lit (3*i+2)) (maFix (GExpr.lit (3*i)) (GExpr.lit (3*i+1))))
      (relA (3*i+2)) := by
  obtain ⟨C, hC, hv⟩ := mxRzCell_channel_pureOf_gen dim aenv lenv 0 (GExpr.lit (3*i+2))
    (maFix (GExpr.lit (3*i)) (GExpr.lit (3*i+1)))
    (by show 0 + (3*i+2) < dim; omega) _
    (maFix_toBaseCom dim aenv lenv 0 (GExpr.lit (3*i)) (GExpr.lit (3*i+1)))
    (maFix_fixes_smul_pureOf dim aenv lenv 0 (GExpr.lit (3*i)) (GExpr.lit (3*i+1))
      (by show 0 + 3*i < dim; omega) (by show 0 + (3*i+1) < dim; omega)
      (by show 3*i ≠ 3*i+1; omega) _
      (maFix_toBaseCom dim aenv lenv 0 (GExpr.lit (3*i)) (GExpr.lit (3*i+1))))
  refine ⟨C, hC, fun f => ?_⟩
  rw [hv f]
  show pureOf dim (update f (0 + (3*i+2)) false) = _
  rw [Nat.zero_add]
  rfl

theorem release_elab_eq {aenv : ArrEnv} (eenv : VarEnv) (f : Nat) (r t c : GExpr) :
    elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c c ⨾ Circ.cif c
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t)) ⨾ Circ.X c)))
      = mxRzCell (.lit (c.eval eenv aenv))
          (maFix (.lit (r.eval eenv aenv)) (.lit (t.eval eenv aenv))) := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  rfl

/-- **★★★★★ THE RELEASE CELL'S LEDGER ENTRY, ON THE ELABORATE.** -/
theorem StL_release {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (r t c : GExpr) (i : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) (hd : 3*i+2 < dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c c ⨾ Circ.cif c
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t)) ⨾ Circ.X c))))
      (relA (3*i+2)) := by
  rw [release_elab_eq eenv f r t c, hr, ht, hc]
  exact StL_release_raw i hd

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
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody]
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
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 4) eenv hfind [iE] hm, hparams, hbody]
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
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody]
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
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show StL dim lenv aenv (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)) (vCas nv)
  rw [Nat.sub_zero, hnE]
  refine StL_unrollAsc dim lenv aenv (fun k => cxA (3*k) (3*k+1)) vCas rfl (fun _ => rfl) nv
    (fun k hk => ?_)
  rw [show (0:Nat) + k = k from Nat.zero_add k]
  exact StL_CX _ _ (3*k) (3*k+1) rfl rfl (by have := hd k hk; omega) (hd k hk) (by omega)

theorem StL_gidneyMeasLastRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) (hi0 : i ≠ 0) (hd : 3*i+2 < dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
      (vMLast i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show StL dim lenv aenv
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 9 = f+8+1 from rfl]
  exact StL_seq (Fa := cxA (3*(i-1)+2) (3*i+2)) (Fb := relA (3*i+2))
    (sl_elab_ite_pos eenv lenv (f+7) _ _ _
      (show (GPred.nonzero (GExpr.lit i)).eval eenv aenv = true by
        show (i != 0) = true; simp [hi0])
      (StL_CX _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega) (by omega)))
    (StL_release eenv lenv f _ _ _ i rfl rfl rfl hd)

theorem StL_gidneyMeasInteriorRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) (hi0 : i ≠ 0) (hd : 3*i+4 < dim) :
    StL dim lenv aenv
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
      (vMInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasInteriorRev_defines
  show StL dim lenv aenv
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp)) _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 11 = f+8+1+1+1 from rfl]
  exact StL_seq (Fa := cxA (3*i+2) (3*(i+1)+1))
      (Fb := fun f => relA (3*i+2) (cxA (3*(i-1)+2) (3*i+2) (cxA (3*i+2) (3*(i+1)) f)))
    (StL_CX _ _ (3*i+2) (3*(i+1)+1) rfl rfl (by omega) (by omega) (by omega))
    (StL_seq (Fa := cxA (3*i+2) (3*(i+1)))
        (Fb := fun f => relA (3*i+2) (cxA (3*(i-1)+2) (3*i+2) f))
      (StL_CX _ _ (3*i+2) (3*(i+1)) rfl rfl (by omega) (by omega) (by omega))
      (StL_seq (Fa := cxA (3*(i-1)+2) (3*i+2)) (Fb := relA (3*i+2))
        (StL_CX _ _ (3*(i-1)+2) (3*i+2) rfl rfl (by omega) (by omega) (by omega))
        (StL_release eenv lenv f _ _ _ i rfl rfl rfl (by omega))))

theorem StL_gidneyMeasFirstRev {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (mp : MapExpr) (hm : mp.isId = true) (hd : 4 < dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args mp))
      vMFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show StL dim lenv aenv
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" args mp)) _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  exact StL_seq (Fa := cxA 2 4) (Fb := fun f => relA 2 (cxA 2 3 f))
    (StL_CX _ _ 2 4 rfl rfl (by omega) (by omega) (by omega))
    (StL_seq (Fa := cxA 2 3) (Fb := relA 2)
      (StL_CX _ _ 2 3 rfl rfl (by omega) (by omega) (by omega))
      (StL_release eenv lenv f _ _ _ 0 rfl rfl rfl (by omega)))

/-! ## §S5. THE COMPOSITE GADGETS -/

theorem StL_gidneyForwardProp {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (mE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j : Nat)
    (hmE : mE.eval eenv aenv = j + 1) (hdim : 3*j+6 <= dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] mp))
      (vFwd j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show StL dim lenv aenv
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] mp)) _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show StL dim lenv aenv (FormalRV.Lang.unrollAsc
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
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine StL_seq (Fa := vFwd j) (Fb := vLast (j+1))
    (StL_gidneyForwardProp eenv lenv f _ _ rfl j ?_ hdim)
    (StL_gidneyLast eenv lenv (f+4) _ _ rfl (j+1) ?_ (by omega) (by omega))
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega

theorem StL_gidneyMeasReverse {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j : Nat)
    (hnE : nE.eval eenv aenv = j + 2) (hdim : 3*j+6 <= dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
      (fun f => vMFirst (vRevSeg j j (vMLast (j+1) f))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show StL dim lenv aenv
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp)) _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  have hloop : StL dim lenv aenv
      (elabAt genv aenv (f + 13) eenv
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))) (vRevSeg j j) := by
    rw [show f + 13 = f+12+1 from rfl, FormalRV.Lang.elab_forRange, hnE]
    show StL dim lenv aenv (FormalRV.Lang.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))
        (j + 2 - 2 - 0)) (vRevSeg j j)
    rw [show j + 2 - 2 - 0 = j from by omega]
    refine StL_unrollAsc dim lenv aenv (fun k => vMInt (j - k)) (vRevSeg j) rfl (fun _ => rfl) j
      (fun k hk => ?_)
    refine StL_gidneyMeasInteriorRev _ lenv f _ _ _ rfl (j - k) ?_ (by omega) (by omega)
    show j + 2 - 2 - (0 + k) = j - k
    omega
  refine StL_seq (Fa := vMLast (j+1)) (Fb := fun f => vMFirst (vRevSeg j j f))
    (StL_gidneyMeasLastRev eenv lenv (f+4) _ _ _ rfl (j+1) ?_ (by omega) (by omega))
    (StL_seq (Fa := vRevSeg j j) (Fb := vMFirst) hloop
      (StL_gidneyMeasFirstRev eenv lenv (f+2) _ _ rfl (by omega)))
  show nE.eval eenv aenv - 1 = j + 1
  rw [hnE]; omega

/-- **★★★★★★ THE WHOLE ELABORATE'S DENSITY CHANNEL, IN CLOSED FORM, AT EVERY WIDTH.** -/
theorem StL_measAdderProg {dim : Nat} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2) (hdim : 3*j+6 <= dim) :
    StL dim lenv aenv (elabAt genv aenv (f + 19) eenv measAdder) (vAll j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show StL dim lenv aenv (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.var "cb"] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact StL_seq (Fa := fun f => vLast (j+1) (vFwd j f))
      (Fb := fun f => vMFirst (vRevSeg j j (vMLast (j+1) (vCas (j+2) f))))
    (StL_gidneyForward eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn hdim)
    (StL_seq (Fa := vCas (j+2)) (Fb := fun f => vMFirst (vRevSeg j j (vMLast (j+1) f)))
      (StL_finalCxCascade eenv lenv (f+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn
        (fun k hk => by omega))
      (StL_gidneyMeasReverse eenv lenv f (GExpr.var "n") (GExpr.var "cb") MapExpr.idM rfl
        j hn hdim))

/-! ## §S6. THE LOWERING'S CHANNEL, AND THE REDUCTION OF `hS` TO A CLASSICAL STATEMENT -/

/-- **★★★★★★ THE CANONICAL PATH'S CHANNEL.**  For every `dim`, every `env` with `n = j+2` and
`3n ≤ dim`, and EVERY `C` the program lowers to, the density channel carries every computational
basis state `|f⟩⟨f|` to the PURE state `|vAll j f⟩⟨vAll j f|`.  This is `S`'s first conjunct,
∀-parametrically, with the witness `g` named. -/
theorem measAdder_lowering_channel (dim : Nat) (env : VarEnv) (j : Nat)
    (hj : nOf env = j + 2) (hdim : 3 * nOf env <= dim)
    (C : BaseCom dim) (hC : lowerProg dim env = some C) (f : Nat -> Bool) :
    c_eval C (pureOf dim f) = pureOf dim (vAll j f) := by
  obtain ⟨C', hC', hv⟩ :=
    StL_measAdderProg (dim := dim) (aenv := []) env env 5 j hj (by rw [hj] at hdim; omega)
  have h1 : lowerProg dim env = some C' := hC'
  rw [h1] at hC
  rw [← Option.some.inj hC]
  exact hv f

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

/-- **★★★★★★ `hS` IS NOW A CLASSICAL STATEMENT.**  Every quantum step of `measAdder_S` — the
lowering, the `n`-fold X-basis measurement, the conditional phase fixups, the purity of the output
— is discharged here; what is left is arithmetic on `Nat → Bool`. -/
theorem measAdder_hS_of_classical (hcl : ∀ j, measAdder_classical_S j) :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env ->
      ∀ C : BaseCom dim, lowerProg dim env = some C -> measAdder_S dim env C := by
  intro dim env hw C hC a b f henc
  obtain ⟨ha, hb, hread, htgt, hcar⟩ := henc
  obtain ⟨hn2, hband⟩ := hw
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  refine ⟨vAll j f, measAdder_lowering_channel dim env j hj hband C hC f, ?_⟩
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

/-! ## §V. THE VERIFIER GATE -/

#print axioms StL_release
#print axioms StL_measAdderProg
#print axioms measAdder_lowering_channel
#print axioms measAdder_hS_of_classical
#verify_clean Exercise.Spec.MeasAdder.mxRzCell_channel_pureOf_gen
#verify_clean Exercise.Spec.MeasAdder.maFix_fixes_smul_pureOf
#verify_clean Exercise.Spec.MeasAdder.StL_release
#verify_clean Exercise.Spec.MeasAdder.StL_measAdderProg
#verify_clean Exercise.Spec.MeasAdder.measAdder_lowering_channel
#verify_clean Exercise.Spec.MeasAdder.measAdder_hS_of_classical
#print axioms vAll_is_measured_reverse_of_the_invariant_state
#verify_clean Exercise.Spec.MeasAdder.measAdder_entry_state
#verify_clean Exercise.Spec.MeasAdder.vAll_is_measured_reverse_of_the_invariant_state

end Exercise.Spec.MeasAdder
