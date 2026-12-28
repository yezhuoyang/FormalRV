import FormalRV.Examples.MeasAdder.Depth
import FormalRV.Shor.Program.Elaborate
import FormalRV.Arithmetic.Adder.Gidney
import FormalRV.Arithmetic.RippleCarryAdder.ClassicalBridge.InputEval
import FormalRV.Core.GateDecompositions
import FormalRV.Verifier.ProofGate

/-!
# The measured adder: qubit wires and record slots in one index space

The ledger `WirL` of `Circ.wires` over the elaborated measured adder: the wire lists in closed
form, the upper bound `wAll_bnd` and the lower bound `wAll_lower`, and the facts about a `CX`
whose target lies outside the register (`cx_out_of_band_target_is_proj0`). `Space` proves the
ledgers of the qubit wires and of the record slots, each in its own index space.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.MeasAdder.Spec

open FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.Programs (measAdder)
open FormalRV.Arithmetic (adder_input_F adder_input_F_at_read_idx adder_input_F_at_target_idx
  adder_input_F_at_carry_idx gidney_target_val_testBit)
open FormalRV.QParam.ExH (circDepth opWires)
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)

/-! ## §W1. The wire lists, in closed form

The release cell is `measANDNRelease r t c s` (`FormalRV/Shor/Program/GidneyPrograms.lean`): the
`measure`'s second index and the `cif`'s index are the record slot `s`, not the carry `c = 3i+2`.
`Circ.wires` returns both indices of `.measure` and the condition index of `.cif`
(`FormalRV/QParam/GateLang.lean`), so `wRel` carries `s`, and so does everything downstream of the
release — `wMLast`, `wMInt`, `wMFirst`, `wRevSeg`, `wAll`.  The forward pass and the cascade
measure nothing.

`gidneyMeasReverse` hands each cell the slot it is to write (`Last ← cb`, interior trip
`m ← cb+1+m`, `First ← cb+n-1`) and the cell records into the `v "cb"` it receives, so `wMLast` /
`wMInt` / `wMFirst` take the slot `s` and the cell index `i` as independent arguments. -/

def wRel (s i : Nat) : List Nat :=
  [3*i+2, 3*i+2, s, s, 3*i+1, 3*i, 3*i+1, 3*i+1, 3*i+2]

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

/-- `s` is the slot the cell is handed; `i` is the cell index.  At the shipped allocation this cell
runs first in the reverse pass (`i = n-1`) and is handed the bottom slot `s = cb`. -/
def wMLast (s i : Nat) : List Nat := [3*(i-1)+2, 3*i+2] ++ wRel s i

/-- Trip `m` of the reverse loop: cell `j - m`, slot `cb + 1 + m`. -/
def wMInt (s i : Nat) : List Nat :=
  [3*i+2, 3*(i+1)+1, 3*i+2, 3*(i+1), 3*(i-1)+2, 3*i+2] ++ wRel s i

/-- Cell `0`, which runs last and is handed the top slot `cb + n - 1`. -/
def wMFirst (s : Nat) : List Nat := [2, 4, 2, 3] ++ wRel s 0

def wRevSeg (cb j : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => wRevSeg cb j m ++ wMInt (cb+1+m) (j - m)

def wAll (cb j : Nat) : List Nat :=
  (wFwd j ++ wLast (j+1))
    ++ (wCas (j+2) ++ (wMLast cb (j+1) ++ (wRevSeg cb j j ++ wMFirst (cb+j+1))))

/-! ## §W2. The composition rules -/

def WirL (env : VarEnv) (aenv : ArrEnv) (c : Circ) (L : List Nat) : Prop :=
  Circ.wires env aenv c = L

theorem WirL_seq {env : VarEnv} {aenv : ArrEnv} {a b : Circ} {La Lb : List Nat}
    (ha : WirL env aenv a La) (hb : WirL env aenv b Lb) :
    WirL env aenv (a ⨾ b) (La ++ Lb) := by
  show Circ.wires env aenv a ++ Circ.wires env aenv b = La ++ Lb
  rw [ha, hb]

theorem WirL_skip {env : VarEnv} {aenv : ArrEnv} : WirL env aenv Circ.skip [] := rfl

/-- **`WirL` is an instance of the one traversal** (`FormalRV/QParamSpec/Core/Ledger.lean`). -/
def wirLLedger (env : VarEnv) (aenv : ArrEnv) : FormalRV.QParamSpec.Core.Ledger (List Nat) :=
  FormalRV.QParamSpec.Core.Ledger.ofList (WirL env aenv) WirL_skip (fun ha hb => WirL_seq ha hb)

private theorem wl_elab_ite_pos {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = true) {L : List Nat}
    (ha : WirL lenv aenv (elabAt genv aenv f eenv a) L) :
    WirL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_pos (Q := fun c => WirL lenv aenv c L) genv aenv f eenv
    a b hp ha

private theorem wl_elab_ite_neg {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = false) {L : List Nat}
    (hbb : WirL lenv aenv (elabAt genv aenv f eenv b) L) :
    WirL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_neg (Q := fun c => WirL lenv aenv c L) genv aenv f eenv a
    b hp hbb

theorem WirL_unrollAsc (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (F : Nat → List Nat) (hg : ∀ k, WirL env aenv (g k) (F k))
    (G : Nat → List Nat) (h0 : G 0 = []) (hs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, WirL env aenv (FormalRV.QParam.unrollAsc g m) (G m) :=
  fun m => (wirLLedger env aenv).unrollAsc F G h0 hs m (fun k _ => hg k)

theorem WirL_unrollAsc_head_rest (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (L0 : List Nat) (F : Nat → List Nat)
    (h0 : WirL env aenv (g 0) L0) (hs : ∀ k, WirL env aenv (g (k+1)) (F k))
    (G : Nat → List Nat) (hG0 : G 0 = L0) (hGs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, WirL env aenv (FormalRV.QParam.unrollAsc g (m+1)) (G m) :=
  fun m => (wirLLedger env aenv).unrollAsc_head_rest L0 F G hG0 hGs m h0 (fun k _ => hs k)

/-! ## §W3. The per-gadget wire ledger -/

theorem gidneyFirst_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (mp : MapExpr) (hm : mp.isId = true) :
    WirL lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args mp)) wFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show WirL lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args mp)) wFirst
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody]
  rfl

theorem gidneyInterior_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i) :
    WirL lenv aenv (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" [iE] mp))
      (wInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyInterior_defines
  show WirL lenv aenv (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" [iE] mp))
    (wInt i)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 4) eenv hfind [iE] hm, hparams, hbody]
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody]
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show WirL lenv aenv (FormalRV.QParam.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)) (wCas nv)
  rw [Nat.sub_zero, hnE]
  refine WirL_unrollAsc lenv aenv (fun k => [3*k, 3*k+1])
    (fun k => ?_) wCas rfl (fun _ => rfl) nv
  rw [show (0:Nat) + k = k from Nat.zero_add k]
  rfl

/-- **The release cell's `Circ.wires`, with the record slot visible.**  `s` is a fourth
argument now and it is genuinely read here: `Circ.wires` returns both indices of `.measure` and the
`.cif` condition, so three of the nine entries are `s`.  Nine entries before, nine after — but three
of them changed value from `3i+2` to `cb+i`. -/
theorem release_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c s : GExpr)
    (i sv : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) (hs : s.eval eenv aenv = sv) :
    WirL lenv aenv (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c s ⨾ Circ.cif s
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c)))) (wRel sv i) := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  show Circ.wires lenv aenv _ = wRel sv i
  simp [Circ.wires, wRel, hr, ht, hc, hs, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H,
    FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X,
    FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz]
  and_intros <;> rfl

/-- The second argument is a slot, not a base: the cell records into the `v "cb"` it is handed,
so the conclusion is `wMLast s i` with `s` and `i` independent. -/
theorem gidneyMeasLastRev_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE sE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i s : Nat)
    (hi : iE.eval eenv aenv = i) (hs : sE.eval eenv aenv = s) (hi0 : i ≠ 0) :
    WirL lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, sE] mp))
      (wMLast s i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show WirL lenv aenv
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, sE] mp)) (wMLast s i)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [iE, sE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hs, show f + 9 = f+8+1 from rfl]
  refine WirL_seq (La := [3*(i-1)+2, 3*i+2]) (Lb := wRel s i)
    (wl_elab_ite_pos eenv lenv (f+7) _ _ _ ?_ rfl)
    (release_elab_wl eenv lenv f _ _ _ _ i s rfl rfl rfl rfl)
  show (i != 0) = true
  simp [hi0]

theorem gidneyMeasInteriorRev_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE sE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i s : Nat)
    (hi : iE.eval eenv aenv = i) (hs : sE.eval eenv aenv = s) :
    WirL lenv aenv
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, sE] mp))
      (wMInt s i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasInteriorRev_defines
  show WirL lenv aenv
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, sE] mp))
    (wMInt s i)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 11) eenv hfind [iE, sE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hs, show f + 11 = f+8+1+1+1 from rfl]
  exact WirL_seq (La := [3*i+2, 3*(i+1)+1]) rfl
    (WirL_seq (La := [3*i+2, 3*(i+1)]) rfl
      (WirL_seq (La := [3*(i-1)+2, 3*i+2]) rfl
        (release_elab_wl eenv lenv f _ _ _ _ i s rfl rfl rfl rfl)))

/-- Stated at the argument list `[sE]`, not an arbitrary one: the body reads it
(`measANDNRelease n0 n1 n2 (v "cb")`), so the statement says which argument is passed.  The
caller passes the top slot `cb + n − 1`, since this cell runs last in the reverse pass. -/
theorem gidneyMeasFirstRev_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (sE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (s : Nat)
    (hs : sE.eval eenv aenv = s) :
    WirL lenv aenv (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" [sE] mp))
      (wMFirst s) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasFirstRev_defines
  show WirL lenv aenv
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" [sE] mp)) (wMFirst s)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 10) eenv hfind [sE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hs, show f + 10 = f+8+1+1 from rfl]
  exact WirL_seq (La := [2, 4]) rfl
    (WirL_seq (La := [2, 3]) rfl
      (release_elab_wl eenv lenv f _ _ _ _ 0 s rfl rfl rfl rfl))

theorem gidneyForwardProp_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1) :
    WirL lenv aenv (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] mp))
      (wFwd j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show WirL lenv aenv
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] mp)) (wFwd j)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show WirL lenv aenv (FormalRV.QParam.unrollAsc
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine WirL_seq (gidneyForwardProp_elab_wl eenv lenv f _ _ rfl j ?_)
    (gidneyLast_elab_wl eenv lenv (f+4) _ _ rfl (j+1) ?_ (by omega))
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega

/-- `gidneyMeasReverse` hands trip `k` the slot `cb+1+k` and hands `gidneyMeasFirstRev` the
slot `(cb+n)-1`; `gidneyMeasLastRev` receives the bare base, which is the bottom slot.  The `show`s
below name those three expressions, so a re-allocation cannot pass silently. -/
theorem gidneyMeasReverse_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j cb : Nat)
    (hnE : nE.eval eenv aenv = j + 2) (hcb : cbE.eval eenv aenv = cb) :
    WirL lenv aenv (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
      (wMLast cb (j+1) ++ (wRevSeg cb j j ++ wMFirst (cb+j+1))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show WirL lenv aenv
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
    (wMLast cb (j+1) ++ (wRevSeg cb j j ++ wMFirst (cb+j+1)))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  have hloop :
      WirL lenv aenv
        (elabAt genv aenv (f + 13) eenv
          (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
            (Circ.call "gidneyMeasInteriorRev"
              [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
               GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1)) (.var "k")]
              MapExpr.idM))) (wRevSeg cb j j) := by
    rw [show f + 13 = f+12+1 from rfl, FormalRV.QParam.elab_forRange, hnE, hcb]
    show WirL lenv aenv (FormalRV.QParam.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit cb) (.lit 1)) (.var "k")] MapExpr.idM))
        (j + 2 - 2 - 0)) (wRevSeg cb j j)
    rw [show j + 2 - 2 - 0 = j from by omega]
    refine WirL_unrollAsc lenv aenv (fun k => wMInt (cb+1+k) (j - k)) (fun k => ?_)
      (wRevSeg cb j) rfl (fun _ => rfl) j
    refine gidneyMeasInteriorRev_elab_wl _ lenv f _ _ _ rfl (j - k) (cb+1+k) ?_ ?_
    · show j + 2 - 2 - (0 + k) = j - k
      omega
    · show cb + 1 + (0 + k) = cb + 1 + k
      omega
  refine WirL_seq (gidneyMeasLastRev_elab_wl eenv lenv (f+4) _ _ _ rfl (j+1) cb ?_ hcb (by omega))
    (WirL_seq hloop (gidneyMeasFirstRev_elab_wl eenv lenv (f+2) _ _ rfl (cb+j+1) ?_))
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega
  · show cbE.eval eenv aenv + nE.eval eenv aenv - 1 = cb + j + 1
    rw [hnE, hcb]; omega

/-- The `show` names the argument list the program passes: `measAdder` is
`Circ.call "gidneyAddMeasured" [.var "n", .mul (.lit 3) (.var "n")] MapExpr.idM`, so a change to
the program fails here.  `hcb` names the same expression, so `measAdder_elab_wires` discharges it
by `rfl` against `FormalRV.Examples.MeasAdder.Spec.cbOf`. -/
theorem measAdderProg_elab_wl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j cb : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2)
    (hcb : (GExpr.mul (GExpr.lit 3) (GExpr.var "n")).eval eenv aenv = cb) :
    WirL lenv aenv (elabAt genv aenv (f + 19) eenv measAdder) (wAll cb j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show WirL lenv aenv (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")]
      MapExpr.idM)) (wAll cb j)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact WirL_seq (gidneyForward_elab_wl eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn)
    (WirL_seq (finalCxCascade_elab_wl eenv lenv (f+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn)
      (gidneyMeasReverse_elab_wl eenv lenv f (GExpr.var "n")
        (GExpr.mul (GExpr.lit 3) (GExpr.var "n")) MapExpr.idM rfl j cb hn hcb))

theorem measAdder_elab_wires (env : VarEnv) (j : Nat) (hj : nOf env = j + 2) :
    Circ.wires env [] (elabProg env) = wAll (cbOf env) j :=
  measAdderProg_elab_wl env env 5 j (cbOf env) hj rfl

/-! ## §W4. The upper bound — `wAll cb j` lives under `max (3(j+2)) (cb+(j+2))`

`Circ.wires` puts qubits and record slots in one index space, and the release records into the
band `[cb, cb+(j+2))`.  At `cb = 37`, `j = 0` the list contains `37` and `38`, which are not
`< 3·2 = 6`, so the bound is stated against an arbitrary `B` dominating both columns
(`3(j+2) ≤ B` and `cb+(j+2) ≤ B`): it names the two numbers the footprint is controlled by.  The
`3(j+2)` form is the case `cb + (j+2) ≤ 3(j+2)`, e.g. `cb = 0`. -/

def WBnd (L : List Nat) (B : Nat) : Prop := ∀ w ∈ L, w < B

theorem WBnd_append {La Lb : List Nat} {B : Nat} (ha : WBnd La B) (hb : WBnd Lb B) :
    WBnd (La ++ Lb) B := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact ha w h
  · exact hb w h

theorem wRel_bnd (s i B : Nat) (h : 3*i+2 < B) (hs : s < B) : WBnd (wRel s i) B := by
  intro w hw; simp [wRel] at hw; omega

theorem wFirst_bnd (B : Nat) (h : 4 < B) : WBnd wFirst B := by
  intro w hw; simp [wFirst] at hw; omega

theorem wInt_bnd (i B : Nat) (h : 3*i+4 < B) : WBnd (wInt i) B := by
  intro w hw; simp [wInt] at hw; omega

theorem wLast_bnd (i B : Nat) (h : 3*i+2 < B) : WBnd (wLast i) B := by
  intro w hw; simp [wLast] at hw; omega

theorem wMLast_bnd (s i B : Nat) (h : 3*i+2 < B) (hs : s < B) : WBnd (wMLast s i) B :=
  WBnd_append (by intro w hw; simp [] at hw; omega) (wRel_bnd s i B h hs)

theorem wMInt_bnd (s i B : Nat) (h : 3*i+4 < B) (hs : s < B) : WBnd (wMInt s i) B :=
  WBnd_append (by intro w hw; simp [] at hw; omega) (wRel_bnd s i B (by omega) hs)

theorem wMFirst_bnd (s B : Nat) (h : 4 < B) (hs : s < B) : WBnd (wMFirst s) B :=
  WBnd_append (by intro w hw; simp [] at hw; omega) (wRel_bnd s 0 B (by omega) hs)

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

/-- The hypothesis `m ≤ j` is needed: trip `m` writes slot `cb+1+m`, so the record bound
`cb + j < B` covers the segment only up to `m = j`, where it is used. -/
theorem wRevSeg_bnd (cb j : Nat) : ∀ (m B : Nat), m ≤ j → 3*j+4 < B → cb + j < B →
    WBnd (wRevSeg cb j m) B := by
  intro m
  induction m with
  | zero => intro B _ _ _ w hw; exact absurd hw (by simp [wRevSeg])
  | succ k ih =>
      intro B hm h hs
      exact WBnd_append (ih B (by omega) h hs)
        (wMInt_bnd (cb+1+k) (j - k) B (by omega) (by omega))

/-- The two-column bound.  `hq` controls the qubit column (`[0, 3n)`) and `hs` the record column
(`[cb, cb+n)`); `Circ.wires` merges them, so a single number can only be an upper bound of both. -/
theorem wAll_bnd (cb j B : Nat) (hq : 3 * (j+2) ≤ B) (hs : cb + (j+2) ≤ B) :
    WBnd (wAll cb j) B :=
  WBnd_append
    (WBnd_append (wFwd_bnd j _ (by omega)) (wLast_bnd (j+1) _ (by omega)))
    (WBnd_append (wCas_bnd (j+2) _ (fun k hk => by omega))
      (WBnd_append (wMLast_bnd cb (j+1) _ (by omega) (by omega))
        (WBnd_append (wRevSeg_bnd cb j j _ (Nat.le_refl j) (by omega) (by omega))
          (wMFirst_bnd (cb+j+1) _ (by omega) (by omega)))))

/-- …and the single-constant bound `3(j+2)`, conditioned: it holds when the record band fits
under the qubit band, e.g. at `cb = 0`.

The program is never in that hypothesis: `cbOf env = 3 * nOf env`, so the hypothesis reads
`3(j+2) + (j+2) ≤ 3(j+2)` and is false at every `j`
(`wAll_bnd_of_cb_small_excludes_the_program`).  This is a fact about the list function `wAll` at
a base the program does not use, not a statement about `measAdder`. -/
theorem wAll_bnd_of_cb_small (cb j : Nat) (h : cb + (j+2) ≤ 3 * (j+2)) :
    WBnd (wAll cb j) (3 * (j+2)) :=
  wAll_bnd cb j _ (Nat.le_refl _) h

/-- The hypothesis of `wAll_bnd_of_cb_small` at the program's own record base `cb = 3n`. -/
theorem wAll_bnd_of_cb_small_excludes_the_program (j : Nat) :
    ¬ (3 * (j+2) + (j+2) ≤ 3 * (j+2)) := by omega

/-! ## §W5. The lower bound — every `w < 3(j+2)` is touched -/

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

theorem mem_wRevSeg (cb j : Nat) : ∀ (m t : Nat), t < m → ∀ w, w ∈ wMInt (cb+1+t) (j - t) →
    w ∈ wRevSeg cb j m := by
  intro m
  induction m with
  | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
  | succ s ih =>
      intro t ht w hw
      show w ∈ wRevSeg cb j s ++ wMInt (cb+1+s) (j - s)
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
      · exact List.mem_append_left _ (ih t h w hw)
      · exact List.mem_append_right _ hw

theorem carry_mem_wRel (s i : Nat) : 3*i+2 ∈ wRel s i := by simp [wRel]

/-- Every wire below `3(j+2)` occurs in `wAll cb j`, for every record base `cb`: a release still
touches its carry wire, and only its outcome goes to a separate slot. -/
theorem wAll_lower (cb j : Nat) : ∀ w, w < 3 * (j+2) → w ∈ wAll cb j := by
  intro w hw
  show w ∈ (wFwd j ++ wLast (j+1)) ++
    (wCas (j+2) ++ (wMLast cb (j+1) ++ (wRevSeg cb j j ++ wMFirst (cb+j+1))))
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
      show w ∈ [2, 4, 2, 3] ++ wRel (cb+j+1) 0
      refine List.mem_append_right _ ?_
      have : w = 3 * 0 + 2 := by omega
      rw [this]; exact carry_mem_wRel (cb+j+1) 0
    · by_cases h1 : k = j + 1
      · -- the last carry, released by `gidneyMeasLastRev`
        refine List.mem_append_left _ ?_
        show w ∈ [3*(j+1-1)+2, 3*(j+1)+2] ++ wRel cb (j+1)
        refine List.mem_append_right _ ?_
        have : w = 3 * (j+1) + 2 := by omega
        rw [this]; exact carry_mem_wRel cb (j+1)
      · -- an interior carry, released inside the descending reverse loop
        refine List.mem_append_right _ (List.mem_append_left _ ?_)
        refine mem_wRevSeg cb j j (j - k) (by omega) w ?_
        show w ∈ [3*(j-(j-k))+2, 3*(j-(j-k)+1)+1, 3*(j-(j-k))+2, 3*(j-(j-k)+1),
                  3*(j-(j-k)-1)+2, 3*(j-(j-k))+2] ++ wRel (cb+1+(j-k)) (j-(j-k))
        refine List.mem_append_right _ ?_
        have he : j - (j - k) = k := by omega
        rw [he]
        have : w = 3 * k + 2 := by omega
        rw [this]; exact carry_mem_wRel (cb+1+(j-k)) k

/-- **The record base itself is in `Circ.wires`, at every `cb` and every width.**  The cell that
runs first in the reverse pass (`gidneyMeasLastRev`, index `j+1`) is handed the bottom slot `cb`, so
`cb` appears in `wRel cb (j+1)`.  This is the parametric engine of §Q10's negative control: it needs
no named `cb` and no named width. -/
theorem cb_mem_wAll (cb j : Nat) : cb ∈ wAll cb j := by
  show cb ∈ (wFwd j ++ wLast (j+1)) ++
    (wCas (j+2) ++ (wMLast cb (j+1) ++ (wRevSeg cb j j ++ wMFirst (cb+j+1))))
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  show cb ∈ [3*(j+1-1)+2, 3*(j+1)+2] ++ wRel cb (j+1)
  exact List.mem_append_right _ (by simp [wRel])

/-! ## §W6. `hRspace` is discharged in §Q8

`measAdder_R_space` is stated on two index spaces — `Circ.qubitWires` (exactly `[0, 3n)`) and
`Circ.measSlots` (exactly `[cb, cb+n)`, with `n` writes) — because the merged `Circ.wires` form is
false at `cb = 37`, `n = 2`.  So the `Circ.wires` ledger above (with `wAll_bnd`) is not its route:
`measAdder_R_space_holds` is discharged in §Q8, from `qAll_*` and `sAll_*`. -/

/-! ## §N0. `hNmoves` — an instance of `hS`, as a derivation -/

/-- The `1 + 1` input satisfies the spec's own precondition, at every `W`-admitted width.
`Encodes`' record contract needs the record base above the data band, `3 * nOf env ≤ cbOf env`,
which is `FormalRV.Examples.MeasAdder.Spec.measAdder_recSep`, an unconditional theorem; the proof
obtains it inside rather than taking it as a hypothesis. -/
theorem encodes_one_one (env : VarEnv) (hn : 2 ≤ nOf env) :
    Encodes env 1 1 (adder_input_F (nOf env) 1 1) := by
  have hcb : 3 * nOf env ≤ cbOf env := measAdder_recSep env
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (1:Nat) < 2 ^ 1 := by omega
      _ ≤ 2 ^ nOf env := Nat.pow_le_pow_right (by omega) (by omega)
  · calc (1:Nat) < 2 ^ 1 := by omega
      _ ≤ 2 ^ nOf env := Nat.pow_le_pow_right (by omega) (by omega)
  · exact fun i hi => adder_input_F_at_read_idx _ _ _ i hi
  · exact fun i hi => adder_input_F_at_target_idx _ _ _ i hi
  · exact fun i _ => adder_input_F_at_carry_idx _ _ _ i
  · exact fun i _ => FormalRV.Arithmetic.adder_input_F_at_high _ _ _ _ (by omega)

/-- **`hNmoves` is an instance of `hS`, and here is the derivation.**  Everything except the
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

/-! ## §N1. A `CX` with its target outside the register is a projector -/

/-- A `CNOT` whose target lies outside the register is the projector `P₀` on its control wire, not
the zero matrix. `pad_ctrl dim m n M = pad_u dim m proj0 + pad_u dim m proj1 * pad_u dim n M`
(`FormalRV/Core/UnitarySem/GateMatricesAndPadding.lean`), and `pad_u_ill_typed` makes only the
second summand zero. -/
theorem cx_out_of_band_target_is_proj0 (dim m n : Nat) (h : dim ≤ n) :
    uc_eval (BaseUCom.CNOT m n : BaseUCom dim) = pad_u dim m proj0 := by
  show ueval_cnot dim m n = _
  unfold ueval_cnot pad_ctrl
  rw [pad_u_ill_typed σx h, Matrix.mul_zero, add_zero]

theorem measAdder_cx24_at_dim3_is_proj0 :
    uc_eval (BaseUCom.CNOT 2 4 : BaseUCom 3) = pad_u 3 2 proj0 :=
  cx_out_of_band_target_is_proj0 3 2 4 (by omega)

/-! ## §N2. The `N` line is in the spec file

`measAdder_N_false_at`, its refutations and `measAdder_N_refuted_holds` are declared in
`GadgetSpec.lean` §5a–§5c, upstream of `measAdderSpec`, so the record discharges its `N_refuted`
field itself.  The two bridges below keep the names `measAdder_N_false_at'` and
`measAdder_N_refuted'` pointing at the record's own field and discharge; §N1/§N3 are the compiled
facts about the out-of-band `CX` that `measAdder_S_at_width_one`'s docstring cites. -/

/-- An abbreviation of `measAdder_N_false_at`. -/
abbrev measAdder_N_false_at' : Prop := measAdder_N_false_at

/-- `measAdder_N_refuted_holds`, for the abbreviation. -/
theorem measAdder_N_refuted' : ¬ measAdder_N_false_at' := measAdder_N_refuted_holds

/-! ## §N3. The out-of-range `CX` is the identity on a zero control

At `n = 1` the program contains `CX 2 3` and `CX 2 4`, whose targets lie outside a register of
dimension 3. By §N1 the emitted operator is `P₀` on control wire `2`. After the first release that
wire is `0`, and on such a state `P₀` is the identity. So these two gates do not refute
`measAdder_S_at_width_one`. -/

theorem cx_out_of_band_target_acts_as_identity (dim m n : Nat) (hn : dim ≤ n) (hm : m < dim)
    (f : Nat → Bool) (hf : f m = false) :
    uc_eval (BaseUCom.CNOT m n : BaseUCom dim) * f_to_vec dim f = f_to_vec dim f := by
  rw [cx_out_of_band_target_is_proj0 dim m n hn]
  show FormalRV.Core.BaseUCom.proj m dim false * f_to_vec dim f = _
  rw [FormalRV.Core.proj_false_on_f_to_vec dim m hm f,
    ite_eq_right (by rw [hf]; exact Bool.false_ne_true)]

/-- …and therefore the whole `Com.embedU` cell is the identity channel on that basis state. -/
theorem cx_out_of_band_channel_is_identity (dim m n : Nat) (hn : dim ≤ n) (hm : m < dim)
    (f : Nat → Bool) (hf : f m = false) :
    FormalRV.Core.BaseCom.c_eval
        (FormalRV.Core.Com.embedU (BaseUCom.CNOT m n) : BaseCom dim)
        (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)
      = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f :=
  FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim _ f f
    (cx_out_of_band_target_acts_as_identity dim m n hn hm f hf)

/-! ## §N4/§N5. The record applications are in §Q9

Both record applications take `measAdder_R_space_holds`, which needs the `Circ.measSlots` column
and therefore cannot be stated before §Q7. -/

end FormalRV.Examples.MeasAdder.Spec
