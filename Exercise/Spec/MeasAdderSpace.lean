/-
  Exercise.Spec.MeasAdderSpace — ★★★ `hRspace` CLOSED, `R_space_split` CLOSED, `hNmoves` reduced,
  and a compiled REPAIR for `hNrefuted`.

  ★ `measAdder_R_space_holds` — both directions, ∀ `dim`, `env`, `n ≥ 2`.  Route: a closed-form
  `Circ.wires` ledger cloned from `MeasAdderDepth` §D4's `SupW` column.  The LOWER bound's
  tightness is witnessed by the RELEASES — one per carry — which is why `3n` is exact and not a
  ceiling.
  ★ `measAdder_R_space_split_holds` — the §R5b companion that was stated but NOT discharged: the
  QUBIT column is exactly `[0,3n)` and the RECORD column is exactly the `n` carries `3i+2`.  This
  supersedes §R5b's one-point `n = 2` measurement, and the "kernel cannot reduce `elabProg` at
  `n ≥ 3`" cap no longer applies — the ledger REWRITES THROUGH the elaborate rather than reducing it.
  ★ `measAdder_N_moves_of_S` — `hNmoves` really is an instance of `hS`, now as a compiled
  derivation rather than a claim: everything but the one `c_eval` step is discharged.

  ⚠⚠ **`hNrefuted` AS SHIPPED IS UNPROVABLE, AND THAT IS A SPEC DEFECT.**
  `measAdder_N_false_at` is a DISJUNCTION and BOTH disjuncts are TRUE of the shipped program:
   * `_coherence` was written as a falsifier for the SUPERSEDED Z-basis release.  The
     owner-authorised X-basis correction makes the equation HOLD — `MeasAdder.lean:610-613` says
     so itself, and the mechanism it cites (`meas_annihilates_disagreeing_offdiagonal`, a Z-basis
     fact) no longer applies to the shipped cells.
   * `_width_one`'s one surviving route is REFUTED HERE: `pad_ctrl` splits as
     `pad_u m proj0 + pad_u m proj1 * pad_u n M`, so an out-of-BAND TARGET kills only the second
     summand — `CX 2 4` at `dim = 3` is `P₀` on wire 2, NOT the zero matrix
     (`measAdder_cx24_at_dim3_is_proj0`), and since wire 2 was just released to `|0⟩` it acts as
     the IDENTITY (`cx_out_of_band_channel_is_identity`).
  ⇒ THE REPAIR IS PROVED — and, since 2026-08-16, LANDED IN `Exercise/Spec/MeasAdder.lean` §5a–§5c
  rather than declared here: `measAdder_N_false_at` IS the four-limb `n = 1` disjunction,
  `measAdder_N_refuted_holds` refutes all four, and `measAdderSpec` no longer takes `hNrefuted`.
  A replacement declared in THIS file could not fill a field of a record declared upstream of it.
  ⚠ NOTHING IS DROPPED SILENTLY: the two retired disjuncts are configurations the program
  SATISFIES; they survive as `measAdder_coherence_at_n2` / `measAdder_S_at_width_one` (positive
  properties, believed true, OPEN) and `measAdder_N_retired` still carries their disjunction.
-/
import Exercise.Spec.MeasAdderDepth
import FormalRV.Shor.Program.Elaborate
import FormalRV.Arithmetic.Adder.Gidney
import FormalRV.Arithmetic.RippleCarryAdder.ClassicalBridge.InputEval
import FormalRV.Core.GateDecompositions
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace Exercise.Spec.MeasAdder

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Lang (elabAt)
open Exercise.Programs (measAdder)
open FormalRV.BQAlgo (adder_input_F adder_input_F_at_read_idx adder_input_F_at_target_idx
  adder_input_F_at_carry_idx gidney_target_val_testBit)
open FormalRV.Lang.ExH (circDepth opWires)
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)

/-! ## §W1. THE WIRE LISTS, IN CLOSED FORM -/

def wRel (i : Nat) : List Nat :=
  [3*i+2, 3*i+2, 3*i+2, 3*i+2, 3*i+1, 3*i, 3*i+1, 3*i+1, 3*i+2]

def wFirst : List Nat := [0, 1, 2, 2, 3, 2, 4]

def wInt (i : Nat) : List Nat :=
  [3*i, 3*i+1, 3*i+2, 3*(i-1)+2, 3*i+2, 3*i+2, 3*(i+1), 3*i+2, 3*(i+1)+1]

def wLast (i : Nat) : List Nat := [3*i, 3*i+1, 3*i+2, 3*(i-1)+2, 3*i+2]

def wFwd : Nat → List Nat
  | 0 => wFirst
  | m+1 => wFwd m ++ wInt (m+1)

def wCas : Nat → List Nat
  | 0 => []
  | m+1 => wCas m ++ [3*m, 3*m+1]

def wMLast (i : Nat) : List Nat := [3*(i-1)+2, 3*i+2] ++ wRel i

def wMInt (i : Nat) : List Nat :=
  [3*i+2, 3*(i+1)+1, 3*i+2, 3*(i+1), 3*(i-1)+2, 3*i+2] ++ wRel i

def wMFirst : List Nat := [2, 4, 2, 3] ++ wRel 0

def wRevSeg (j : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => wRevSeg j m ++ wMInt (j - m)

def wAll (j : Nat) : List Nat :=
  (wFwd j ++ wLast (j+1)) ++ (wCas (j+2) ++ (wMLast (j+1) ++ (wRevSeg j j ++ wMFirst)))

/-! ## §W2. THE COMPOSITION RULES -/

def WirL (env : VarEnv) (aenv : ArrEnv) (c : Circ) (L : List Nat) : Prop :=
  Circ.wires env aenv c = L

theorem WirL_seq {env : VarEnv} {aenv : ArrEnv} {a b : Circ} {La Lb : List Nat}
    (ha : WirL env aenv a La) (hb : WirL env aenv b Lb) :
    WirL env aenv (a ⨾ b) (La ++ Lb) := by
  show Circ.wires env aenv a ++ Circ.wires env aenv b = La ++ Lb
  rw [ha, hb]

theorem WirL_skip {env : VarEnv} {aenv : ArrEnv} : WirL env aenv Circ.skip [] := rfl

/-- ★ **`WirL` IS AN INSTANCE OF THE ONE TRAVERSAL** (`Exercise/Core/Ledger.lean`). -/
def wirLLedger (env : VarEnv) (aenv : ArrEnv) : Exercise.Core.Ledger (List Nat) :=
  Exercise.Core.Ledger.ofList (WirL env aenv) WirL_skip (fun ha hb => WirL_seq ha hb)

private theorem wl_elab_ite_pos {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = true) {L : List Nat}
    (ha : WirL lenv aenv (elabAt genv aenv f eenv a) L) :
    WirL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  Exercise.Core.Ledger.elab_ite_pos (Q := fun c => WirL lenv aenv c L) genv aenv f eenv a b hp ha

private theorem wl_elab_ite_neg {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = false) {L : List Nat}
    (hbb : WirL lenv aenv (elabAt genv aenv f eenv b) L) :
    WirL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  Exercise.Core.Ledger.elab_ite_neg (Q := fun c => WirL lenv aenv c L) genv aenv f eenv a b hp hbb

theorem WirL_unrollAsc (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (F : Nat → List Nat) (hg : ∀ k, WirL env aenv (g k) (F k))
    (G : Nat → List Nat) (h0 : G 0 = []) (hs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, WirL env aenv (FormalRV.Lang.unrollAsc g m) (G m) :=
  fun m => (wirLLedger env aenv).unrollAsc F G h0 hs m (fun k _ => hg k)

theorem WirL_unrollAsc_head_rest (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (L0 : List Nat) (F : Nat → List Nat)
    (h0 : WirL env aenv (g 0) L0) (hs : ∀ k, WirL env aenv (g (k+1)) (F k))
    (G : Nat → List Nat) (hG0 : G 0 = L0) (hGs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, WirL env aenv (FormalRV.Lang.unrollAsc g (m+1)) (G m) :=
  fun m => (wirLLedger env aenv).unrollAsc_head_rest L0 F G hG0 hGs m h0 (fun k _ => hs k)

/-! ## §W3. THE PER-GADGET WIRE LEDGER -/

theorem gidneyFirst_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (mp : MapExpr) (hm : mp.isId = true) :
    WirL lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args mp)) wFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show WirL lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args mp)) wFirst
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody]
  rfl

theorem gidneyInterior_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i) :
    WirL lenv aenv (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" [iE] mp))
      (wInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyInterior_defines
  show WirL lenv aenv (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" [iE] mp))
    (wInt i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 4) eenv hfind [iE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi]
  rfl

theorem gidneyLast_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i) (hi0 : i ≠ 0) :
    WirL lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" [iE] mp))
      (wLast i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyLast_defines
  show WirL lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" [iE] mp))
    (wLast i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi]
  refine WirL_seq (La := [3*i, 3*i+1, 3*i+2]) (Lb := [3*(i-1)+2, 3*i+2]) rfl
    (wl_elab_ite_pos eenv lenv (f+1) _ _ _ ?_ rfl)
  show (i != 0) = true
  simp [hi0]

theorem finalCxCascade_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (nv : Nat) (hnE : nE.eval eenv aenv = nv) :
    WirL lenv aenv (elabAt genv aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] mp))
      (wCas nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := finalCxCascade_defines
  show WirL lenv aenv (elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] mp))
    (wCas nv)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show WirL lenv aenv (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)) (wCas nv)
  rw [Nat.sub_zero, hnE]
  refine WirL_unrollAsc lenv aenv (fun k => [3*k, 3*k+1])
    (fun k => ?_) wCas rfl (fun _ => rfl) nv
  rw [show (0:Nat) + k = k from Nat.zero_add k]
  rfl

theorem release_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c : GExpr) (i : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) :
    WirL lenv aenv (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c c ⨾ Circ.cif c
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c)))) (wRel i) := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  show Circ.wires lenv aenv _ = wRel i
  simp [Circ.wires, wRel, hr, ht, hc, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_H,
    FormalRV.Lang.elab_measure, FormalRV.Lang.elab_cif, FormalRV.Lang.elab_X,
    FormalRV.Lang.elab_ctrl, FormalRV.Lang.elab_Rz]
  and_intros <;> rfl

theorem gidneyMeasLastRev_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) (hi0 : i ≠ 0) :
    WirL lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
      (wMLast i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show WirL lenv aenv
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) (wMLast i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 9 = f+8+1 from rfl]
  refine WirL_seq (La := [3*(i-1)+2, 3*i+2]) (Lb := wRel i)
    (wl_elab_ite_pos eenv lenv (f+7) _ _ _ ?_ rfl)
    (release_elab_wl eenv lenv f _ _ _ i rfl rfl rfl)
  show (i != 0) = true
  simp [hi0]

theorem gidneyMeasInteriorRev_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) :
    WirL lenv aenv
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
      (wMInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasInteriorRev_defines
  show WirL lenv aenv
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
    (wMInt i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 11 = f+8+1+1+1 from rfl]
  exact WirL_seq (La := [3*i+2, 3*(i+1)+1]) rfl
    (WirL_seq (La := [3*i+2, 3*(i+1)]) rfl
      (WirL_seq (La := [3*(i-1)+2, 3*i+2]) rfl
        (release_elab_wl eenv lenv f _ _ _ i rfl rfl rfl)))

theorem gidneyMeasFirstRev_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (mp : MapExpr) (hm : mp.isId = true) :
    WirL lenv aenv (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args mp))
      wMFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show WirL lenv aenv
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" args mp)) wMFirst
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  exact WirL_seq (La := [2, 4]) rfl
    (WirL_seq (La := [2, 3]) rfl
      (release_elab_wl eenv lenv f _ _ _ 0 rfl rfl rfl))

theorem gidneyForwardProp_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1) :
    WirL lenv aenv (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] mp))
      (wFwd j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show WirL lenv aenv
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] mp)) (wFwd j)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show WirL lenv aenv (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+6) (("i", (0:Nat) + k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
          (Circ.call "gidneyFirst" [] MapExpr.idM)))
      (mE.eval eenv aenv - 0)) (wFwd j)
  rw [hmE, Nat.sub_zero]
  refine WirL_unrollAsc_head_rest lenv aenv wFirst (fun k => wInt (k+1)) ?_ ?_
    wFwd rfl (fun _ => rfl) j
  · exact wl_elab_ite_neg _ lenv (f+5) _ _ _ rfl
      (gidneyFirst_elab_wl (("i", (0:Nat) + 0) :: eenv) lenv (f+1) _ _ rfl)
  · intro k
    refine wl_elab_ite_pos _ lenv (f+5) _ _ _ rfl
      (gidneyInterior_elab_wl (("i", (0:Nat) + (k+1)) :: eenv) lenv f _ _ rfl (k+1) ?_)
    show (0:Nat) + (k+1) = k+1
    omega

theorem gidneyForward_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2) :
    WirL lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] mp))
      (wFwd j ++ wLast (j+1)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  show WirL lenv aenv (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] mp))
    (wFwd j ++ wLast (j+1))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine WirL_seq (gidneyForwardProp_elab_wl eenv lenv f _ _ rfl j ?_)
    (gidneyLast_elab_wl eenv lenv (f+4) _ _ rfl (j+1) ?_ (by omega))
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega

theorem gidneyMeasReverse_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j : Nat)
    (hnE : nE.eval eenv aenv = j + 2) :
    WirL lenv aenv (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
      (wMLast (j+1) ++ (wRevSeg j j ++ wMFirst)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show WirL lenv aenv
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
    (wMLast (j+1) ++ (wRevSeg j j ++ wMFirst))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  have hloop :
      WirL lenv aenv
        (elabAt genv aenv (f + 13) eenv
          (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
            (Circ.call "gidneyMeasInteriorRev"
              [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
               .lit (cbE.eval eenv aenv)] MapExpr.idM))) (wRevSeg j j) := by
    rw [show f + 13 = f+12+1 from rfl, FormalRV.Lang.elab_forRange, hnE]
    show WirL lenv aenv (FormalRV.Lang.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))
        (j + 2 - 2 - 0)) (wRevSeg j j)
    rw [show j + 2 - 2 - 0 = j from by omega]
    refine WirL_unrollAsc lenv aenv (fun k => wMInt (j - k)) (fun k => ?_)
      (wRevSeg j) rfl (fun _ => rfl) j
    refine gidneyMeasInteriorRev_elab_wl _ lenv f _ _ _ rfl (j - k) ?_
    show j + 2 - 2 - (0 + k) = j - k
    omega
  refine WirL_seq (gidneyMeasLastRev_elab_wl eenv lenv (f+4) _ _ _ rfl (j+1) ?_ (by omega))
    (WirL_seq hloop (gidneyMeasFirstRev_elab_wl eenv lenv (f+2) _ _ rfl))
  show nE.eval eenv aenv - 1 = j + 1
  rw [hnE]; omega

theorem measAdderProg_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2) :
    WirL lenv aenv (elabAt genv aenv (f + 19) eenv measAdder) (wAll j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show WirL lenv aenv (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) (wAll j)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.var "cb"] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact WirL_seq (gidneyForward_elab_wl eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn)
    (WirL_seq (finalCxCascade_elab_wl eenv lenv (f+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn)
      (gidneyMeasReverse_elab_wl eenv lenv f (GExpr.var "n") (GExpr.var "cb") MapExpr.idM rfl
        j hn))

theorem measAdder_elab_wires (env : VarEnv) (j : Nat) (hj : nOf env = j + 2) :
    Circ.wires env [] (elabProg env) = wAll j :=
  measAdderProg_elab_wl env env 5 j hj

/-! ## §W4. THE UPPER BOUND — every wire of `wAll j` is `< 3(j+2)` -/

def WBnd (L : List Nat) (B : Nat) : Prop := ∀ w ∈ L, w < B

theorem WBnd_append {La Lb : List Nat} {B : Nat} (ha : WBnd La B) (hb : WBnd Lb B) :
    WBnd (La ++ Lb) B := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact ha w h
  · exact hb w h

theorem wRel_bnd (i B : Nat) (h : 3*i+2 < B) : WBnd (wRel i) B := by
  intro w hw; simp [wRel] at hw; omega

theorem wFirst_bnd (B : Nat) (h : 4 < B) : WBnd wFirst B := by
  intro w hw; simp [wFirst] at hw; omega

theorem wInt_bnd (i B : Nat) (h : 3*i+4 < B) : WBnd (wInt i) B := by
  intro w hw; simp [wInt] at hw; omega

theorem wLast_bnd (i B : Nat) (h : 3*i+2 < B) : WBnd (wLast i) B := by
  intro w hw; simp [wLast] at hw; omega

theorem wMLast_bnd (i B : Nat) (h : 3*i+2 < B) : WBnd (wMLast i) B :=
  WBnd_append (by intro w hw; simp [] at hw; omega) (wRel_bnd i B h)

theorem wMInt_bnd (i B : Nat) (h : 3*i+4 < B) : WBnd (wMInt i) B :=
  WBnd_append (by intro w hw; simp [] at hw; omega) (wRel_bnd i B (by omega))

theorem wMFirst_bnd (B : Nat) (h : 4 < B) : WBnd wMFirst B :=
  WBnd_append (by intro w hw; simp [] at hw; omega) (wRel_bnd 0 B (by omega))

theorem wFwd_bnd : ∀ (m B : Nat), 3*m+4 < B → WBnd (wFwd m) B := by
  intro m
  induction m with
  | zero => intro B h; exact wFirst_bnd B (by omega)
  | succ k ih =>
      intro B h
      exact WBnd_append (ih B (by omega)) (wInt_bnd (k+1) B (by omega))

theorem wCas_bnd : ∀ (m B : Nat), (∀ k, k < m → 3*k+1 < B) → WBnd (wCas m) B := by
  intro m
  induction m with
  | zero => intro B _ w hw; exact absurd hw (by simp [wCas])
  | succ k ih =>
      intro B h
      refine WBnd_append (ih B (fun t ht => h t (by omega))) ?_
      intro w hw
      simp [] at hw
      have := h k (by omega)
      omega

theorem wRevSeg_bnd (j : Nat) : ∀ (m B : Nat), 3*j+4 < B → WBnd (wRevSeg j m) B := by
  intro m
  induction m with
  | zero => intro B _ w hw; exact absurd hw (by simp [wRevSeg])
  | succ k ih =>
      intro B h
      exact WBnd_append (ih B h) (wMInt_bnd (j - k) B (by omega))

theorem wAll_bnd (j : Nat) : WBnd (wAll j) (3 * (j+2)) :=
  WBnd_append
    (WBnd_append (wFwd_bnd j _ (by omega)) (wLast_bnd (j+1) _ (by omega)))
    (WBnd_append (wCas_bnd (j+2) _ (fun k hk => by omega))
      (WBnd_append (wMLast_bnd (j+1) _ (by omega))
        (WBnd_append (wRevSeg_bnd j j _ (by omega)) (wMFirst_bnd _ (by omega)))))

/-! ## §W5. THE LOWER BOUND — every `w < 3(j+2)` IS touched -/

theorem mem_wCas : ∀ (m k : Nat), k < m → 3*k ∈ wCas m ∧ 3*k+1 ∈ wCas m := by
  intro m
  induction m with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ t ih =>
      intro k hk
      show 3*k ∈ wCas t ++ [3*t, 3*t+1] ∧ 3*k+1 ∈ wCas t ++ [3*t, 3*t+1]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact ⟨List.mem_append_left _ (ih k h).1, List.mem_append_left _ (ih k h).2⟩
      · exact ⟨List.mem_append_right _ (by simp), List.mem_append_right _ (by simp)⟩

theorem mem_wRevSeg (j : Nat) : ∀ (m t : Nat), t < m → ∀ w, w ∈ wMInt (j - t) →
    w ∈ wRevSeg j m := by
  intro m
  induction m with
  | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
  | succ s ih =>
      intro t ht w hw
      show w ∈ wRevSeg j s ++ wMInt (j - s)
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
      · exact List.mem_append_left _ (ih t h w hw)
      · exact List.mem_append_right _ hw

theorem carry_mem_wRel (i : Nat) : 3*i+2 ∈ wRel i := by simp [wRel]

theorem wAll_lower (j : Nat) : ∀ w, w < 3 * (j+2) → w ∈ wAll j := by
  intro w hw
  show w ∈ (wFwd j ++ wLast (j+1)) ++ (wCas (j+2) ++ (wMLast (j+1) ++ (wRevSeg j j ++ wMFirst)))
  refine List.mem_append_right _ ?_
  have hr3 : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  rcases hr3 with hr | hr | hr
  · -- w = 3k
    refine List.mem_append_left _ ?_
    have hk : w = 3 * (w / 3) := by omega
    have hkl : w / 3 < j + 2 := by omega
    have := (mem_wCas (j+2) (w/3) hkl).1
    rw [← hk] at this
    exact this
  · -- w = 3k+1
    refine List.mem_append_left _ ?_
    have hk : w = 3 * (w / 3) + 1 := by omega
    have hkl : w / 3 < j + 2 := by omega
    have := (mem_wCas (j+2) (w/3) hkl).2
    rw [← hk] at this
    exact this
  · -- w = 3k+2
    refine List.mem_append_right _ ?_
    have hk : w = 3 * (w / 3) + 2 := by omega
    have hkl : w / 3 < j + 2 := by omega
    set k := w / 3 with hkdef
    by_cases h0 : k = 0
    · -- the first carry, released by `gidneyMeasFirstRev`
      refine List.mem_append_right _ (List.mem_append_right _ ?_)
      show w ∈ [2, 4, 2, 3] ++ wRel 0
      refine List.mem_append_right _ ?_
      have : w = 3 * 0 + 2 := by omega
      rw [this]; exact carry_mem_wRel 0
    · by_cases h1 : k = j + 1
      · -- the last carry, released by `gidneyMeasLastRev`
        refine List.mem_append_left _ ?_
        show w ∈ [3*(j+1-1)+2, 3*(j+1)+2] ++ wRel (j+1)
        refine List.mem_append_right _ ?_
        have : w = 3 * (j+1) + 2 := by omega
        rw [this]; exact carry_mem_wRel (j+1)
      · -- an interior carry, released inside the descending reverse loop
        refine List.mem_append_right _ (List.mem_append_left _ ?_)
        refine mem_wRevSeg j j (j - k) (by omega) w ?_
        show w ∈ [3*(j-(j-k))+2, 3*(j-(j-k)+1)+1, 3*(j-(j-k))+2, 3*(j-(j-k)+1),
                  3*(j-(j-k)-1)+2, 3*(j-(j-k))+2] ++ wRel (j-(j-k))
        refine List.mem_append_right _ ?_
        have he : j - (j - k) = k := by omega
        rw [he]
        have : w = 3 * k + 2 := by omega
        rw [this]; exact carry_mem_wRel k

/-! ## §W6. `hRspace`, DISCHARGED -/

theorem measAdder_R_space_holds : measAdder_R_space := by
  intro dim env hw
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by have := hw.1; omega⟩
  rw [measAdder_elab_wires env j hj, hj]
  exact ⟨wAll_bnd j, wAll_lower j⟩


/-! ## §N0. `hNmoves` — AN INSTANCE OF `hS`, AS A DERIVATION -/

/-- The `1 + 1` input satisfies the spec's own precondition, at every `W`-admitted width. -/
theorem encodes_one_one (env : VarEnv) (hn : 2 ≤ nOf env) :
    Encodes env 1 1 (adder_input_F (nOf env) 1 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (1:Nat) < 2 ^ 1 := by omega
      _ ≤ 2 ^ nOf env := Nat.pow_le_pow_right (by omega) (by omega)
  · calc (1:Nat) < 2 ^ 1 := by omega
      _ ≤ 2 ^ nOf env := Nat.pow_le_pow_right (by omega) (by omega)
  · exact fun i hi => adder_input_F_at_read_idx _ _ _ i hi
  · exact fun i hi => adder_input_F_at_target_idx _ _ _ i hi
  · exact fun i _ => adder_input_F_at_carry_idx _ _ _ i

/-- **`hNmoves` IS AN INSTANCE OF `hS`, AND HERE IS THE DERIVATION.**  Everything except the
`c_eval` step is discharged: the encoding precondition, the input bit, the modular reduction and
the decoder inversion.  What is left is exactly `hS`. -/
theorem measAdder_N_moves_of_S
    (hS : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C) :
    measAdder_N_moves := by
  intro dim env hw
  obtain ⟨C, hC, _⟩ := measAdder_lowers_holds dim env hw
  have hn : 2 ≤ nOf env := hw.1
  obtain ⟨g, hg1, hg2, _, _⟩ :=
    hS dim env hw C hC 1 1 (adder_input_F (nOf env) 1 1) (encodes_one_one env hn)
  have hpow : 4 ≤ 2 ^ nOf env := by
    calc (4:Nat) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ nOf env := Nat.pow_le_pow_right (by omega) hn
  have h2 : (1 + 1) % 2 ^ nOf env = 2 := Nat.mod_eq_of_lt (by omega)
  rw [h2] at hg2
  refine ⟨C, g, hC, hg1, ?_, ?_⟩
  · rw [adder_input_F_at_target_idx _ _ _ 1 (by omega)]
    rfl
  · have hb := gidney_target_val_testBit (nOf env) g 1 (by omega)
    rw [hg2] at hb
    exact hb.symm.trans rfl


/-! ## §N1. THE CITED ROUTE IS A PROJECTOR, NOT THE ZERO MATRIX -/

/-- ⚠⚠ **`CX 2 4` AT `dim = 3` IS `P₀` ON WIRE 2 — NOT THE ZERO MATRIX.**
`pad_ctrl dim m n M = pad_u dim m proj0 + pad_u dim m proj1 * pad_u dim n M`
(`GateMatricesAndPadding.lean:325`).  `pad_u_ill_typed` kills only the SECOND summand when the
TARGET is out of range; the first survives.  So the route `measAdder_S_at_width_one`'s (was `measAdder_N_false_at_width_one`)
docstring names — "`pad_u` off the register is the ZERO matrix" — does not reach `c_eval … = 0`. -/
theorem cx_out_of_band_target_is_proj0 (dim m n : Nat) (h : dim ≤ n) :
    uc_eval (BaseUCom.CNOT m n : BaseUCom dim) = pad_u dim m proj0 := by
  show ueval_cnot dim m n = _
  unfold ueval_cnot pad_ctrl
  rw [pad_u_ill_typed σx h, Matrix.mul_zero, add_zero]

theorem measAdder_cx24_at_dim3_is_proj0 :
    uc_eval (BaseUCom.CNOT 2 4 : BaseUCom 3) = pad_u 3 2 proj0 :=
  cx_out_of_band_target_is_proj0 3 2 4 (by omega)

/-! ## §N2. THE REPAIRED `N` — LANDED IN THE SPEC FILE, 2026-08-16

★★ **THIS SECTION IS NOW A POINTER, AND THAT IS THE POINT.**  It used to declare
`measAdder_N_false_at'` (a REPLACEMENT for the shipped `N_false_at`), its four refuted limbs and
`measAdder_N_refuted'`.  A replacement declared HERE could never fill `measAdderSpec`'s
`N_refuted` field, because `measAdderSpec` is declared in `MeasAdder.lean`, UPSTREAM of this
file — so the record went on taking `hNrefuted` as an open hypothesis while a compiled proof of a
lookalike sat in a downstream module.  That is the "second rail" shape, and it is now closed.

⇒ The repair has been LANDED where the record is.  `Exercise/Spec/MeasAdder.lean` §5a–§5c carries
`measAdder_N_false_at` (the four-limb `n = 1` disjunction), all four refutations — including the
space limb, moved from here — and `measAdder_N_refuted_holds`; `measAdderSpec` supplies the field
itself and has NINE hypotheses instead of ten.  The two retired disjuncts survive there as
`measAdder_coherence_at_n2` and `measAdder_S_at_width_one` (named POSITIVE properties, believed
true, OPEN), `measAdder_N_retired` still carries their disjunction, and the newly-proposed `n = 1`
coherence falsifier is stated — and left OPEN — as `measAdder_N_false_at_coherence_width_one`.

★ The adjudication in this file's header was re-verified before it was acted on; §N1/§N3 below are
the compiled half of it and are unchanged. -/

/-- ★ The old name, kept as a one-line bridge, so a lane holding a reference to `N_false_at'`
lands on the SHIPPED field rather than on a lookalike. -/
abbrev measAdder_N_false_at' : Prop := measAdder_N_false_at

/-- ★ …and the old refutation name, now literally the record's own discharge. -/
theorem measAdder_N_refuted' : ¬ measAdder_N_false_at' := measAdder_N_refuted_holds


/-! ## §N3. THE ROUTE THE OLD `N` NAMED, KILLED DECISIVELY

`measAdder_S_at_width_one`'s docstring (as `measAdder_N_false_at_width_one`) said the surviving
refutation route is that at
`dim = 3` or `4` the program writes wires `3`/`4` and `pad_u` off the register is the ZERO matrix.
§N1 shows the emitted operator is `P₀` on the CONTROL wire, not `0`.  Here is the consequence: on
the state the program is actually in at that point — carry wire `2` already released to `|0⟩` — the
out-of-band `CX` acts as the **IDENTITY**.  The route does not merely fail to be a proof; the fact
it asserts is the opposite of the truth. -/

theorem cx_out_of_band_target_acts_as_identity (dim m n : Nat) (hn : dim ≤ n) (hm : m < dim)
    (f : Nat → Bool) (hf : f m = false) :
    uc_eval (BaseUCom.CNOT m n : BaseUCom dim) * f_to_vec dim f = f_to_vec dim f := by
  rw [cx_out_of_band_target_is_proj0 dim m n hn]
  show FormalRV.Framework.BaseUCom.proj m dim false * f_to_vec dim f = _
  rw [FormalRV.Framework.proj_false_on_f_to_vec dim m hm f, if_neg (by rw [hf]; exact Bool.false_ne_true)]

/-- …and therefore the whole `Com.embedU` cell is the identity CHANNEL on that basis state. -/
theorem cx_out_of_band_channel_is_identity (dim m n : Nat) (hn : dim ≤ n) (hm : m < dim)
    (f : Nat → Bool) (hf : f m = false) :
    FormalRV.Framework.BaseCom.c_eval
        (FormalRV.Framework.Com.embedU (BaseUCom.CNOT m n) : BaseCom dim)
        (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)
      = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f :=
  FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim _ f f
    (cx_out_of_band_target_acts_as_identity dim m n hn hm f hf)

/-! ## §N4. THE RECORD, WITH THE REPAIRED `N` — MeasAdder IS 8 OF 10

★★ Routed through `measAdderSpec` itself since 2026-08-16, instead of re-spelling the ten fields
here.  Re-spelling them is what let the repaired `N` sit in a SECOND record the rest of the suite
never consumed; there is one record now, and this is an application of it. -/

noncomputable def measAdderSpec_repairedN
    (hS : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (hA : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env) :
    GadgetSpec :=
  measAdderSpec measAdder_lowers_holds measAdder_loopsLive_holds hS hA measAdder_R_holds
    measAdder_R_depth_holds measAdder_R_space_holds measAdder_R_same_object_holds
    (measAdder_N_moves_of_S hS)

/-- ★ The repaired record is about the same circuit, at the same environment and fuel. -/
theorem measAdderSpec_repairedN_prog
    (hS : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (hA : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env) :
    (measAdderSpec_repairedN hS hA).prog = measAdder
      ∧ (measAdderSpec_repairedN hS hA).genv = gidneyGadgets
      ∧ (measAdderSpec_repairedN hS hA).fuel [] = 24 :=
  ⟨rfl, rfl, rfl⟩

/-! ## §N5. AND `hRspace` IN THE SHIPPED RECORD'S OWN SLOT — EIGHT OF TEN, `N` REPAIRED

★★★ **`hNrefuted` IS GONE FROM THIS SIGNATURE, 2026-08-16.**  It used to be the third hypothesis
here and it was UNSATISFIABLE against the shipped `N_false_at`; the field is now discharged inside
`measAdderSpec` by `measAdder_N_refuted_holds`, against the REPAIRED `N_false_at`.  TWO hypotheses
are left — `hS` and `hA` — and both are the semantic column. -/

noncomputable def measAdderSpec_sixSlotsFilled
    (hS : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (hA : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env) :
    GadgetSpec :=
  measAdderSpec_fiveSlotsFilled hS hA measAdder_R_space_holds (measAdder_N_moves_of_S hS)

/-! ## §Q1. THE WIRE LISTS, IN CLOSED FORM -/

def qRel (i : Nat) : List Nat :=
  [3*i+2, 3*i+2, 3*i+1, 3*i, 3*i+1, 3*i+1, 3*i+2]

def qFirst : List Nat := [0, 1, 2, 2, 3, 2, 4]

def qInt (i : Nat) : List Nat :=
  [3*i, 3*i+1, 3*i+2, 3*(i-1)+2, 3*i+2, 3*i+2, 3*(i+1), 3*i+2, 3*(i+1)+1]

def qLast (i : Nat) : List Nat := [3*i, 3*i+1, 3*i+2, 3*(i-1)+2, 3*i+2]

def qFwd : Nat → List Nat
  | 0 => qFirst
  | m+1 => qFwd m ++ qInt (m+1)

def qCas : Nat → List Nat
  | 0 => []
  | m+1 => qCas m ++ [3*m, 3*m+1]

def qMLast (i : Nat) : List Nat := [3*(i-1)+2, 3*i+2] ++ qRel i

def qMInt (i : Nat) : List Nat :=
  [3*i+2, 3*(i+1)+1, 3*i+2, 3*(i+1), 3*(i-1)+2, 3*i+2] ++ qRel i

def qMFirst : List Nat := [2, 4, 2, 3] ++ qRel 0

def qRevSeg (j : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => qRevSeg j m ++ qMInt (j - m)

def qAll (j : Nat) : List Nat :=
  (qFwd j ++ qLast (j+1)) ++ (qCas (j+2) ++ (qMLast (j+1) ++ (qRevSeg j j ++ qMFirst)))

/-! ## §Q2. THE COMPOSITION RULES -/

def QubL (env : VarEnv) (aenv : ArrEnv) (c : Circ) (L : List Nat) : Prop :=
  Circ.qubitWires env aenv c = L

theorem QubL_seq {env : VarEnv} {aenv : ArrEnv} {a b : Circ} {La Lb : List Nat}
    (ha : QubL env aenv a La) (hb : QubL env aenv b Lb) :
    QubL env aenv (a ⨾ b) (La ++ Lb) := by
  show Circ.qubitWires env aenv a ++ Circ.qubitWires env aenv b = La ++ Lb
  rw [ha, hb]

theorem QubL_skip {env : VarEnv} {aenv : ArrEnv} : QubL env aenv Circ.skip [] := rfl

/-- ★ **`QubL` IS AN INSTANCE OF THE ONE TRAVERSAL** (`Exercise/Core/Ledger.lean`). -/
def qubLLedger (env : VarEnv) (aenv : ArrEnv) : Exercise.Core.Ledger (List Nat) :=
  Exercise.Core.Ledger.ofList (QubL env aenv) QubL_skip (fun ha hb => QubL_seq ha hb)

private theorem ql_elab_ite_pos {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = true) {L : List Nat}
    (ha : QubL lenv aenv (elabAt genv aenv f eenv a) L) :
    QubL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  Exercise.Core.Ledger.elab_ite_pos (Q := fun c => QubL lenv aenv c L) genv aenv f eenv a b hp ha

private theorem ql_elab_ite_neg {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = false) {L : List Nat}
    (hbb : QubL lenv aenv (elabAt genv aenv f eenv b) L) :
    QubL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  Exercise.Core.Ledger.elab_ite_neg (Q := fun c => QubL lenv aenv c L) genv aenv f eenv a b hp hbb

theorem QubL_unrollAsc (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (F : Nat → List Nat) (hg : ∀ k, QubL env aenv (g k) (F k))
    (G : Nat → List Nat) (h0 : G 0 = []) (hs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, QubL env aenv (FormalRV.Lang.unrollAsc g m) (G m) :=
  fun m => (qubLLedger env aenv).unrollAsc F G h0 hs m (fun k _ => hg k)

theorem QubL_unrollAsc_head_rest (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (L0 : List Nat) (F : Nat → List Nat)
    (h0 : QubL env aenv (g 0) L0) (hs : ∀ k, QubL env aenv (g (k+1)) (F k))
    (G : Nat → List Nat) (hG0 : G 0 = L0) (hGs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, QubL env aenv (FormalRV.Lang.unrollAsc g (m+1)) (G m) :=
  fun m => (qubLLedger env aenv).unrollAsc_head_rest L0 F G hG0 hGs m h0 (fun k _ => hs k)

/-! ## §Q3. THE PER-GADGET WIRE LEDGER -/

theorem gidneyFirst_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (mp : MapExpr) (hm : mp.isId = true) :
    QubL lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args mp)) qFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show QubL lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args mp)) qFirst
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody]
  rfl

theorem gidneyInterior_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i) :
    QubL lenv aenv (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" [iE] mp))
      (qInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyInterior_defines
  show QubL lenv aenv (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" [iE] mp))
    (qInt i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 4) eenv hfind [iE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi]
  rfl

theorem gidneyLast_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i) (hi0 : i ≠ 0) :
    QubL lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" [iE] mp))
      (qLast i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyLast_defines
  show QubL lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" [iE] mp))
    (qLast i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi]
  refine QubL_seq (La := [3*i, 3*i+1, 3*i+2]) (Lb := [3*(i-1)+2, 3*i+2]) rfl
    (ql_elab_ite_pos eenv lenv (f+1) _ _ _ ?_ rfl)
  show (i != 0) = true
  simp [hi0]

theorem finalCxCascade_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (nv : Nat) (hnE : nE.eval eenv aenv = nv) :
    QubL lenv aenv (elabAt genv aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] mp))
      (qCas nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := finalCxCascade_defines
  show QubL lenv aenv (elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] mp))
    (qCas nv)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show QubL lenv aenv (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)) (qCas nv)
  rw [Nat.sub_zero, hnE]
  refine QubL_unrollAsc lenv aenv (fun k => [3*k, 3*k+1])
    (fun k => ?_) qCas rfl (fun _ => rfl) nv
  rw [show (0:Nat) + k = k from Nat.zero_add k]
  rfl

theorem release_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c : GExpr) (i : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) :
    QubL lenv aenv (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c c ⨾ Circ.cif c
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c)))) (qRel i) := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  show Circ.qubitWires lenv aenv _ = qRel i
  simp [Circ.qubitWires, qRel, hr, ht, hc, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_H,
    FormalRV.Lang.elab_measure, FormalRV.Lang.elab_cif, FormalRV.Lang.elab_X,
    FormalRV.Lang.elab_ctrl, FormalRV.Lang.elab_Rz]
  and_intros <;> rfl

theorem gidneyMeasLastRev_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) (hi0 : i ≠ 0) :
    QubL lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
      (qMLast i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show QubL lenv aenv
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) (qMLast i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 9 = f+8+1 from rfl]
  refine QubL_seq (La := [3*(i-1)+2, 3*i+2]) (Lb := qRel i)
    (ql_elab_ite_pos eenv lenv (f+7) _ _ _ ?_ rfl)
    (release_elab_ql eenv lenv f _ _ _ i rfl rfl rfl)
  show (i != 0) = true
  simp [hi0]

theorem gidneyMeasInteriorRev_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) :
    QubL lenv aenv
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
      (qMInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasInteriorRev_defines
  show QubL lenv aenv
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
    (qMInt i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 11 = f+8+1+1+1 from rfl]
  exact QubL_seq (La := [3*i+2, 3*(i+1)+1]) rfl
    (QubL_seq (La := [3*i+2, 3*(i+1)]) rfl
      (QubL_seq (La := [3*(i-1)+2, 3*i+2]) rfl
        (release_elab_ql eenv lenv f _ _ _ i rfl rfl rfl)))

theorem gidneyMeasFirstRev_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (mp : MapExpr) (hm : mp.isId = true) :
    QubL lenv aenv (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args mp))
      qMFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show QubL lenv aenv
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" args mp)) qMFirst
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  exact QubL_seq (La := [2, 4]) rfl
    (QubL_seq (La := [2, 3]) rfl
      (release_elab_ql eenv lenv f _ _ _ 0 rfl rfl rfl))

theorem gidneyForwardProp_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1) :
    QubL lenv aenv (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] mp))
      (qFwd j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show QubL lenv aenv
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] mp)) (qFwd j)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show QubL lenv aenv (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+6) (("i", (0:Nat) + k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
          (Circ.call "gidneyFirst" [] MapExpr.idM)))
      (mE.eval eenv aenv - 0)) (qFwd j)
  rw [hmE, Nat.sub_zero]
  refine QubL_unrollAsc_head_rest lenv aenv qFirst (fun k => qInt (k+1)) ?_ ?_
    qFwd rfl (fun _ => rfl) j
  · exact ql_elab_ite_neg _ lenv (f+5) _ _ _ rfl
      (gidneyFirst_elab_ql (("i", (0:Nat) + 0) :: eenv) lenv (f+1) _ _ rfl)
  · intro k
    refine ql_elab_ite_pos _ lenv (f+5) _ _ _ rfl
      (gidneyInterior_elab_ql (("i", (0:Nat) + (k+1)) :: eenv) lenv f _ _ rfl (k+1) ?_)
    show (0:Nat) + (k+1) = k+1
    omega

theorem gidneyForward_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2) :
    QubL lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] mp))
      (qFwd j ++ qLast (j+1)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  show QubL lenv aenv (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] mp))
    (qFwd j ++ qLast (j+1))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine QubL_seq (gidneyForwardProp_elab_ql eenv lenv f _ _ rfl j ?_)
    (gidneyLast_elab_ql eenv lenv (f+4) _ _ rfl (j+1) ?_ (by omega))
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega

theorem gidneyMeasReverse_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j : Nat)
    (hnE : nE.eval eenv aenv = j + 2) :
    QubL lenv aenv (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
      (qMLast (j+1) ++ (qRevSeg j j ++ qMFirst)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show QubL lenv aenv
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
    (qMLast (j+1) ++ (qRevSeg j j ++ qMFirst))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  have hloop :
      QubL lenv aenv
        (elabAt genv aenv (f + 13) eenv
          (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
            (Circ.call "gidneyMeasInteriorRev"
              [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
               .lit (cbE.eval eenv aenv)] MapExpr.idM))) (qRevSeg j j) := by
    rw [show f + 13 = f+12+1 from rfl, FormalRV.Lang.elab_forRange, hnE]
    show QubL lenv aenv (FormalRV.Lang.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))
        (j + 2 - 2 - 0)) (qRevSeg j j)
    rw [show j + 2 - 2 - 0 = j from by omega]
    refine QubL_unrollAsc lenv aenv (fun k => qMInt (j - k)) (fun k => ?_)
      (qRevSeg j) rfl (fun _ => rfl) j
    refine gidneyMeasInteriorRev_elab_ql _ lenv f _ _ _ rfl (j - k) ?_
    show j + 2 - 2 - (0 + k) = j - k
    omega
  refine QubL_seq (gidneyMeasLastRev_elab_ql eenv lenv (f+4) _ _ _ rfl (j+1) ?_ (by omega))
    (QubL_seq hloop (gidneyMeasFirstRev_elab_ql eenv lenv (f+2) _ _ rfl))
  show nE.eval eenv aenv - 1 = j + 1
  rw [hnE]; omega

theorem measAdderProg_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2) :
    QubL lenv aenv (elabAt genv aenv (f + 19) eenv measAdder) (qAll j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show QubL lenv aenv (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) (qAll j)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.var "cb"] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact QubL_seq (gidneyForward_elab_ql eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn)
    (QubL_seq (finalCxCascade_elab_ql eenv lenv (f+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn)
      (gidneyMeasReverse_elab_ql eenv lenv f (GExpr.var "n") (GExpr.var "cb") MapExpr.idM rfl
        j hn))

theorem measAdder_elab_qubitWires (env : VarEnv) (j : Nat) (hj : nOf env = j + 2) :
    Circ.qubitWires env [] (elabProg env) = qAll j :=
  measAdderProg_elab_ql env env 5 j hj

/-! ## §Q4. THE UPPER BOUND — every wire of `qAll j` is `< 3(j+2)` -/

def QBnd (L : List Nat) (B : Nat) : Prop := ∀ w ∈ L, w < B

theorem QBnd_append {La Lb : List Nat} {B : Nat} (ha : QBnd La B) (hb : QBnd Lb B) :
    QBnd (La ++ Lb) B := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact ha w h
  · exact hb w h

theorem qRel_bnd (i B : Nat) (h : 3*i+2 < B) : QBnd (qRel i) B := by
  intro w hw; simp [qRel] at hw; omega

theorem qFirst_bnd (B : Nat) (h : 4 < B) : QBnd qFirst B := by
  intro w hw; simp [qFirst] at hw; omega

theorem qInt_bnd (i B : Nat) (h : 3*i+4 < B) : QBnd (qInt i) B := by
  intro w hw; simp [qInt] at hw; omega

theorem qLast_bnd (i B : Nat) (h : 3*i+2 < B) : QBnd (qLast i) B := by
  intro w hw; simp [qLast] at hw; omega

theorem qMLast_bnd (i B : Nat) (h : 3*i+2 < B) : QBnd (qMLast i) B :=
  QBnd_append (by intro w hw; simp [] at hw; omega) (qRel_bnd i B h)

theorem qMInt_bnd (i B : Nat) (h : 3*i+4 < B) : QBnd (qMInt i) B :=
  QBnd_append (by intro w hw; simp [] at hw; omega) (qRel_bnd i B (by omega))

theorem qMFirst_bnd (B : Nat) (h : 4 < B) : QBnd qMFirst B :=
  QBnd_append (by intro w hw; simp [] at hw; omega) (qRel_bnd 0 B (by omega))

theorem qFwd_bnd : ∀ (m B : Nat), 3*m+4 < B → QBnd (qFwd m) B := by
  intro m
  induction m with
  | zero => intro B h; exact qFirst_bnd B (by omega)
  | succ k ih =>
      intro B h
      exact QBnd_append (ih B (by omega)) (qInt_bnd (k+1) B (by omega))

theorem qCas_bnd : ∀ (m B : Nat), (∀ k, k < m → 3*k+1 < B) → QBnd (qCas m) B := by
  intro m
  induction m with
  | zero => intro B _ w hw; exact absurd hw (by simp [qCas])
  | succ k ih =>
      intro B h
      refine QBnd_append (ih B (fun t ht => h t (by omega))) ?_
      intro w hw
      simp [] at hw
      have := h k (by omega)
      omega

theorem qRevSeg_bnd (j : Nat) : ∀ (m B : Nat), 3*j+4 < B → QBnd (qRevSeg j m) B := by
  intro m
  induction m with
  | zero => intro B _ w hw; exact absurd hw (by simp [qRevSeg])
  | succ k ih =>
      intro B h
      exact QBnd_append (ih B h) (qMInt_bnd (j - k) B (by omega))

theorem qAll_bnd (j : Nat) : QBnd (qAll j) (3 * (j+2)) :=
  QBnd_append
    (QBnd_append (qFwd_bnd j _ (by omega)) (qLast_bnd (j+1) _ (by omega)))
    (QBnd_append (qCas_bnd (j+2) _ (fun k hk => by omega))
      (QBnd_append (qMLast_bnd (j+1) _ (by omega))
        (QBnd_append (qRevSeg_bnd j j _ (by omega)) (qMFirst_bnd _ (by omega)))))

/-! ## §Q5. THE LOWER BOUND — every `w < 3(j+2)` IS touched -/

theorem mem_qCas : ∀ (m k : Nat), k < m → 3*k ∈ qCas m ∧ 3*k+1 ∈ qCas m := by
  intro m
  induction m with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ t ih =>
      intro k hk
      show 3*k ∈ qCas t ++ [3*t, 3*t+1] ∧ 3*k+1 ∈ qCas t ++ [3*t, 3*t+1]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact ⟨List.mem_append_left _ (ih k h).1, List.mem_append_left _ (ih k h).2⟩
      · exact ⟨List.mem_append_right _ (by simp), List.mem_append_right _ (by simp)⟩

theorem mem_qRevSeg (j : Nat) : ∀ (m t : Nat), t < m → ∀ w, w ∈ qMInt (j - t) →
    w ∈ qRevSeg j m := by
  intro m
  induction m with
  | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
  | succ s ih =>
      intro t ht w hw
      show w ∈ qRevSeg j s ++ qMInt (j - s)
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
      · exact List.mem_append_left _ (ih t h w hw)
      · exact List.mem_append_right _ hw

theorem carry_mem_qRel (i : Nat) : 3*i+2 ∈ qRel i := by simp [qRel]

theorem qAll_lower (j : Nat) : ∀ w, w < 3 * (j+2) → w ∈ qAll j := by
  intro w hw
  show w ∈ (qFwd j ++ qLast (j+1)) ++ (qCas (j+2) ++ (qMLast (j+1) ++ (qRevSeg j j ++ qMFirst)))
  refine List.mem_append_right _ ?_
  have hr3 : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  rcases hr3 with hr | hr | hr
  · -- w = 3k
    refine List.mem_append_left _ ?_
    have hk : w = 3 * (w / 3) := by omega
    have hkl : w / 3 < j + 2 := by omega
    have := (mem_qCas (j+2) (w/3) hkl).1
    rw [← hk] at this
    exact this
  · -- w = 3k+1
    refine List.mem_append_left _ ?_
    have hk : w = 3 * (w / 3) + 1 := by omega
    have hkl : w / 3 < j + 2 := by omega
    have := (mem_qCas (j+2) (w/3) hkl).2
    rw [← hk] at this
    exact this
  · -- w = 3k+2
    refine List.mem_append_right _ ?_
    have hk : w = 3 * (w / 3) + 2 := by omega
    have hkl : w / 3 < j + 2 := by omega
    set k := w / 3 with hkdef
    by_cases h0 : k = 0
    · -- the first carry, released by `gidneyMeasFirstRev`
      refine List.mem_append_right _ (List.mem_append_right _ ?_)
      show w ∈ [2, 4, 2, 3] ++ qRel 0
      refine List.mem_append_right _ ?_
      have : w = 3 * 0 + 2 := by omega
      rw [this]; exact carry_mem_qRel 0
    · by_cases h1 : k = j + 1
      · -- the last carry, released by `gidneyMeasLastRev`
        refine List.mem_append_left _ ?_
        show w ∈ [3*(j+1-1)+2, 3*(j+1)+2] ++ qRel (j+1)
        refine List.mem_append_right _ ?_
        have : w = 3 * (j+1) + 2 := by omega
        rw [this]; exact carry_mem_qRel (j+1)
      · -- an interior carry, released inside the descending reverse loop
        refine List.mem_append_right _ (List.mem_append_left _ ?_)
        refine mem_qRevSeg j j (j - k) (by omega) w ?_
        show w ∈ [3*(j-(j-k))+2, 3*(j-(j-k)+1)+1, 3*(j-(j-k))+2, 3*(j-(j-k)+1),
                  3*(j-(j-k)-1)+2, 3*(j-(j-k))+2] ++ qRel (j-(j-k))
        refine List.mem_append_right _ ?_
        have he : j - (j - k) = k := by omega
        rw [he]
        have : w = 3 * k + 2 := by omega
        rw [this]; exact carry_mem_qRel k

/-! ## §Q6. THE RECORD COLUMN — `Circ.measSlots` -/

def sRel (i : Nat) : List Nat := [3*i+2]
def sMLast (i : Nat) : List Nat := [3*i+2]
def sMInt (i : Nat) : List Nat := [3*i+2]
def sMFirst : List Nat := [2]

def sRevSeg (j : Nat) : Nat -> List Nat
  | 0 => []
  | m+1 => sRevSeg j m ++ sMInt (j - m)

def sAll (j : Nat) : List Nat := sMLast (j+1) ++ (sRevSeg j j ++ sMFirst)

theorem sRevSeg_length (j : Nat) : forall m, (sRevSeg j m).length = m := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      show (sRevSeg j k ++ sMInt (j - k)).length = k + 1
      rw [List.length_append, ih]
      rfl

theorem mem_sRevSeg (j : Nat) : forall (m : Nat), forall s, s ∈ sRevSeg j m ->
    ∃ t, t < m ∧ s = 3 * (j - t) + 2 := by
  intro m
  induction m with
  | zero => intro s hs; exact absurd hs (by simp [sRevSeg])
  | succ k ih =>
      intro s hs
      replace hs : s ∈ sRevSeg j k ++ sMInt (j - k) := hs
      rcases List.mem_append.mp hs with h | h
      · obtain ⟨t, ht, hts⟩ := ih s h
        exact ⟨t, by omega, hts⟩
      · refine ⟨k, by omega, ?_⟩
        simpa [sMInt] using h


/-! ## §Q7. THE RECORD LEDGER — `Circ.measSlots` on the elaborate -/

def SloL (env : VarEnv) (aenv : ArrEnv) (c : Circ) (L : List Nat) : Prop :=
  Circ.measSlots c env aenv = L

theorem SloL_seq {env : VarEnv} {aenv : ArrEnv} {a b : Circ} {La Lb : List Nat}
    (ha : SloL env aenv a La) (hb : SloL env aenv b Lb) :
    SloL env aenv (a ⨾ b) (La ++ Lb) := by
  show Circ.measSlots a env aenv ++ Circ.measSlots b env aenv = La ++ Lb
  rw [ha, hb]

theorem SloL_skip {env : VarEnv} {aenv : ArrEnv} : SloL env aenv Circ.skip [] := rfl

/-- ★ **`SloL` IS AN INSTANCE OF THE ONE TRAVERSAL** (`Exercise/Core/Ledger.lean`). -/
def sloLLedger (env : VarEnv) (aenv : ArrEnv) : Exercise.Core.Ledger (List Nat) :=
  Exercise.Core.Ledger.ofList (SloL env aenv) SloL_skip (fun ha hb => SloL_seq ha hb)

private theorem sl_elab_ite_pos {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = true) {L : List Nat}
    (ha : SloL lenv aenv (elabAt genv aenv f eenv a) L) :
    SloL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  Exercise.Core.Ledger.elab_ite_pos (Q := fun c => SloL lenv aenv c L) genv aenv f eenv a b hp ha

private theorem sl_elab_ite_any {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ)
    (ha : SloL lenv aenv (elabAt genv aenv f eenv a) [])
    (hb : SloL lenv aenv (elabAt genv aenv f eenv b) []) :
    SloL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) [] :=
  Exercise.Core.Ledger.elab_ite_any (Q := fun c => SloL lenv aenv c []) genv aenv f eenv p a b ha hb

private theorem sl_elab_ite_neg {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = false) {L : List Nat}
    (hbb : SloL lenv aenv (elabAt genv aenv f eenv b) L) :
    SloL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  Exercise.Core.Ledger.elab_ite_neg (Q := fun c => SloL lenv aenv c L) genv aenv f eenv a b hp hbb

theorem SloL_unrollAsc (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (F : Nat → List Nat) (hg : ∀ k, SloL env aenv (g k) (F k))
    (G : Nat → List Nat) (h0 : G 0 = []) (hs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, SloL env aenv (FormalRV.Lang.unrollAsc g m) (G m) :=
  fun m => (sloLLedger env aenv).unrollAsc F G h0 hs m (fun k _ => hg k)

theorem SloL_unrollAsc_head_rest (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (L0 : List Nat) (F : Nat → List Nat)
    (h0 : SloL env aenv (g 0) L0) (hs : ∀ k, SloL env aenv (g (k+1)) (F k))
    (G : Nat → List Nat) (hG0 : G 0 = L0) (hGs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, SloL env aenv (FormalRV.Lang.unrollAsc g (m+1)) (G m) :=
  fun m => (sloLLedger env aenv).unrollAsc_head_rest L0 F G hG0 hGs m h0 (fun k _ => hs k)

def sNone : Nat → List Nat
  | 0 => []
  | m+1 => sNone m ++ []

theorem gidneyFirst_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (mp : MapExpr) (hm : mp.isId = true) :
    SloL lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args mp)) [] := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show SloL lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args mp)) []
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody]
  rfl

theorem gidneyInterior_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) :
    SloL lenv aenv (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" [iE] mp)) [] := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyInterior_defines
  show SloL lenv aenv (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" [iE] mp)) []
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 4) eenv hfind [iE] hm, hparams, hbody]
  rfl

theorem gidneyLast_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) :
    SloL lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" [iE] mp)) [] := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyLast_defines
  show SloL lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" [iE] mp)) []
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody,
    show f + 3 = f+1+1+1 from rfl]
  exact SloL_seq (La := []) (Lb := []) rfl
    (sl_elab_ite_any eenv lenv (f+1) _ _ _ rfl rfl)

theorem finalCxCascade_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (nv : Nat) (hnE : nE.eval eenv aenv = nv) :
    SloL lenv aenv (elabAt genv aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] mp))
      (sNone nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := finalCxCascade_defines
  show SloL lenv aenv (elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] mp))
    (sNone nv)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show SloL lenv aenv (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)) (sNone nv)
  rw [Nat.sub_zero, hnE]
  refine SloL_unrollAsc lenv aenv (fun _ => []) (fun k => ?_) sNone rfl (fun _ => rfl) nv
  rfl

theorem release_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c : GExpr) (i : Nat)
    (hc : c.eval eenv aenv = 3*i+2) :
    SloL lenv aenv (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c c ⨾ Circ.cif c
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c)))) (sRel i) := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  show Circ.measSlots _ lenv aenv = sRel i
  simp [Circ.measSlots, sRel, hc, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_H,
    FormalRV.Lang.elab_measure, FormalRV.Lang.elab_cif, FormalRV.Lang.elab_X,
    FormalRV.Lang.elab_ctrl, FormalRV.Lang.elab_Rz]
  rfl

theorem gidneyMeasLastRev_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) :
    SloL lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
      (sMLast i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show SloL lenv aenv
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) (sMLast i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 9 = f+8+1 from rfl]
  exact SloL_seq (La := []) (Lb := sRel i)
    (sl_elab_ite_any eenv lenv (f+7) _ _ _ rfl rfl)
    (release_elab_sl eenv lenv f _ _ _ i rfl)

theorem gidneyMeasInteriorRev_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) :
    SloL lenv aenv
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
      (sMInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasInteriorRev_defines
  show SloL lenv aenv
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
    (sMInt i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 11 = f+8+1+1+1 from rfl]
  exact SloL_seq (La := []) rfl
    (SloL_seq (La := []) rfl
      (SloL_seq (La := []) rfl
        (release_elab_sl eenv lenv f _ _ _ i rfl)))

theorem gidneyMeasFirstRev_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (mp : MapExpr) (hm : mp.isId = true) :
    SloL lenv aenv (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args mp))
      sMFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show SloL lenv aenv
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" args mp)) sMFirst
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  exact SloL_seq (La := []) rfl
    (SloL_seq (La := []) rfl
      (release_elab_sl eenv lenv f _ _ _ 0 rfl))

theorem gidneyForwardProp_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1) :
    SloL lenv aenv (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] mp))
      (sNone j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show SloL lenv aenv
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] mp)) (sNone j)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show SloL lenv aenv (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+6) (("i", (0:Nat) + k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
          (Circ.call "gidneyFirst" [] MapExpr.idM)))
      (mE.eval eenv aenv - 0)) (sNone j)
  rw [hmE, Nat.sub_zero]
  refine SloL_unrollAsc_head_rest lenv aenv [] (fun _ => []) ?_ ?_
    sNone rfl (fun _ => rfl) j
  · exact sl_elab_ite_neg _ lenv (f+5) _ _ _ rfl
      (gidneyFirst_elab_sl (("i", (0:Nat) + 0) :: eenv) lenv (f+1) _ _ rfl)
  · intro k
    exact sl_elab_ite_pos _ lenv (f+5) _ _ _ rfl
      (gidneyInterior_elab_sl (("i", (0:Nat) + (k+1)) :: eenv) lenv f _ _ rfl)

theorem gidneyForward_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2) :
    SloL lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] mp))
      (sNone j ++ []) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  show SloL lenv aenv (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] mp))
    (sNone j ++ [])
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine SloL_seq (gidneyForwardProp_elab_sl eenv lenv f _ _ rfl j ?_)
    (gidneyLast_elab_sl eenv lenv (f+4) _ _ rfl)
  show nE.eval eenv aenv - 1 = j + 1
  rw [hnE]; omega

theorem gidneyMeasReverse_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j : Nat)
    (hnE : nE.eval eenv aenv = j + 2) :
    SloL lenv aenv (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
      (sMLast (j+1) ++ (sRevSeg j j ++ sMFirst)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show SloL lenv aenv
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
    (sMLast (j+1) ++ (sRevSeg j j ++ sMFirst))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  have hloop :
      SloL lenv aenv
        (elabAt genv aenv (f + 13) eenv
          (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
            (Circ.call "gidneyMeasInteriorRev"
              [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
               .lit (cbE.eval eenv aenv)] MapExpr.idM))) (sRevSeg j j) := by
    rw [show f + 13 = f+12+1 from rfl, FormalRV.Lang.elab_forRange, hnE]
    show SloL lenv aenv (FormalRV.Lang.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))
        (j + 2 - 2 - 0)) (sRevSeg j j)
    rw [show j + 2 - 2 - 0 = j from by omega]
    refine SloL_unrollAsc lenv aenv (fun k => sMInt (j - k)) (fun k => ?_)
      (sRevSeg j) rfl (fun _ => rfl) j
    refine gidneyMeasInteriorRev_elab_sl _ lenv f _ _ _ rfl (j - k) ?_
    show j + 2 - 2 - (0 + k) = j - k
    omega
  refine SloL_seq (gidneyMeasLastRev_elab_sl eenv lenv (f+4) _ _ _ rfl (j+1) ?_)
    (SloL_seq hloop (gidneyMeasFirstRev_elab_sl eenv lenv (f+2) _ _ rfl))
  show nE.eval eenv aenv - 1 = j + 1
  rw [hnE]; omega

theorem measAdderProg_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2) :
    SloL lenv aenv (elabAt genv aenv (f + 19) eenv measAdder)
      ((sNone j ++ []) ++ (sNone (j+2) ++ sAll j)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show SloL lenv aenv (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM))
    ((sNone j ++ []) ++ (sNone (j+2) ++ sAll j))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.var "cb"] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact SloL_seq (gidneyForward_elab_sl eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn)
    (SloL_seq (finalCxCascade_elab_sl eenv lenv (f+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn)
      (gidneyMeasReverse_elab_sl eenv lenv f (GExpr.var "n") (GExpr.var "cb") MapExpr.idM rfl
        j hn))

theorem sNone_eq_nil : ∀ m, sNone m = [] := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih => show sNone k ++ [] = []; rw [ih]; rfl

theorem measAdder_elab_measSlots (env : VarEnv) (j : Nat) (hj : nOf env = j + 2) :
    Circ.measSlots (elabProg env) env [] = sAll j := by
  have h := measAdderProg_elab_sl env env 5 j hj
  show Circ.measSlots (elabProg env) env [] = _
  rw [show Circ.measSlots (elabProg env) env []
        = (sNone j ++ []) ++ (sNone (j+2) ++ sAll j) from h,
    sNone_eq_nil, sNone_eq_nil]
  rfl

/-! ## §Q8. `measAdder_R_space_split`, DISCHARGED -/

theorem sAll_length (j : Nat) : (sAll j).length = j + 2 := by
  show (sMLast (j+1) ++ (sRevSeg j j ++ sMFirst)).length = j + 2
  rw [List.length_append, List.length_append, sRevSeg_length]
  simp only [sMLast, sMFirst, List.length_cons, List.length_nil]
  omega

theorem sAll_carries (j : Nat) : ∀ s ∈ sAll j, ∃ i, i < j + 2 ∧ s = 3 * i + 2 := by
  intro s hs
  replace hs : s ∈ sMLast (j+1) ++ (sRevSeg j j ++ sMFirst) := hs
  rcases List.mem_append.mp hs with h | h
  · exact ⟨j+1, by omega, by simpa [sMLast] using h⟩
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨t, ht, hts⟩ := mem_sRevSeg j j s h
      exact ⟨j - t, by omega, hts⟩
    · exact ⟨0, by omega, by simpa [sMFirst] using h⟩

theorem measAdder_R_space_split_holds : measAdder_R_space_split := by
  intro dim env hw
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by have := hw.1; omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [measAdder_elab_qubitWires env j hj, hj]; exact qAll_bnd j
  · rw [measAdder_elab_qubitWires env j hj, hj]; exact qAll_lower j
  · rw [measAdder_elab_measSlots env j hj, hj]; exact sAll_length j
  · rw [measAdder_elab_measSlots env j hj, hj]; exact sAll_carries j

#print axioms measAdder_R_space_holds
#print axioms measAdder_N_moves_of_S
#print axioms measAdder_N_refuted'
#print axioms measAdderSpec_repairedN
#print axioms measAdderSpec_sixSlotsFilled

#verify_clean Exercise.Spec.MeasAdder.measAdder_elab_wires
#verify_clean Exercise.Spec.MeasAdder.wAll_bnd
#verify_clean Exercise.Spec.MeasAdder.wAll_lower
#verify_clean Exercise.Spec.MeasAdder.measAdder_R_space_holds
#verify_clean Exercise.Spec.MeasAdder.encodes_one_one
#verify_clean Exercise.Spec.MeasAdder.measAdder_N_moves_of_S
#verify_clean Exercise.Spec.MeasAdder.cx_out_of_band_target_is_proj0
#verify_clean Exercise.Spec.MeasAdder.measAdder_cx24_at_dim3_is_proj0
#verify_clean Exercise.Spec.MeasAdder.cx_out_of_band_target_acts_as_identity
#verify_clean Exercise.Spec.MeasAdder.cx_out_of_band_channel_is_identity
#verify_clean Exercise.Spec.MeasAdder.measAdder_N_refuted'
#verify_clean Exercise.Spec.MeasAdder.measAdderSpec_repairedN
#verify_clean Exercise.Spec.MeasAdder.measAdderSpec_sixSlotsFilled

#print axioms measAdder_elab_qubitWires
#print axioms measAdder_elab_measSlots
#print axioms measAdder_R_space_split_holds
#verify_clean Exercise.Spec.MeasAdder.measAdder_elab_qubitWires
#verify_clean Exercise.Spec.MeasAdder.measAdder_elab_measSlots
#verify_clean Exercise.Spec.MeasAdder.measAdder_R_space_split_holds


end Exercise.Spec.MeasAdder
