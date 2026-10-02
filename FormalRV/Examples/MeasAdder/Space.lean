/-
  FormalRV.Examples.MeasAdder.Space — ★★★ `hRspace` CLOSED, `R_space_split` CLOSED, `hNmoves` reduced,
  and a compiled REPAIR for `hNrefuted`.

  ★ `measAdder_R_space_holds` — both directions, ∀ `dim`, `env`, `n ≥ 2`, on BOTH index spaces.
  The LOWER bound's tightness is witnessed by the RELEASES — one per carry — which is why `3n` is
  exact and not a ceiling.
  ★ `measAdder_R_space_split_holds` — the §R5b companion that was stated but NOT discharged: the
  QUBIT column is exactly `[0,3n)` and the RECORD column is exactly the `n` slots `cb + i`.  This
  supersedes §R5b's one-point `n = 2` measurement, and the "kernel cannot reduce `elabProg` at
  `n ≥ 3`" cap no longer applies — the ledger REWRITES THROUGH the elaborate rather than reducing it.

  ## ★★★★★★ 2026-08-19 — TWO PROGRAM-LAYER CHANGES LANDED, AND THIS FILE CARRIES BOTH

  **(1) `cb` LEFT `params`; THE RECORD BASE IS `3n`.**  `MeasAdderLegacy.prog` is `params n` /
  `program[q: 3·n, c: n]:` with body `gidneyAddMeasured(n, 3·n) @ id()`, so the shipped term is
  `Circ.call "gidneyAddMeasured" [.var "n", .mul (.lit 3) (.var "n")] MapExpr.idM` and
  `FormalRV.Examples.MeasAdder.Spec.cbOf env = (mul (lit 3) (var "n")).eval env []`.  The three whole-program ledger
  theorems (`measAdderProg_elab_wl` / `_ql` / `_sl`) named `GExpr.var "cb"` in their `show` and
  therefore stopped being about the program — they FAILED TO COMPILE, which is the loud failure the
  root asked for.  They now name the expression the program passes, and their `hcb` hypothesis is
  `(GExpr.mul (GExpr.lit 3) (GExpr.var "n")).eval eenv aenv = cb`, discharged by `rfl` against
  `cbOf` at the one call site.
  ⇒ `MeasAdderSpace.encodes_one_one` LOST ITS `hcb` ARGUMENT: `3 * nOf env ≤ cbOf env` is
  `FormalRV.Examples.MeasAdder.Spec.measAdder_recSep`, an unconditional theorem, so carrying it as a hypothesis would be
  the "clause never instantiated" shape the root deleted from `measAdder_W`.  `measAdder_N_moves_of_S`
  used to feed it `hw.2.2.1`; `W`'s arity is 3 now and that projection is a DIFFERENT conjunct
  (`cbOf env + nOf env ≤ dim`) — it too failed loudly and is now `measAdder_recSep env`.
  ⇒ `adder_input_F_above_band` is now a ONE-LINE BRIDGE to `FormalRV.Examples.MeasAdder.Spec.adder_input_F_eq_false_of_band_le`.
  The root landed that theorem upstream with the identical statement; keeping a second proof here
  would be a second rail.  The NAME is kept because `FormalRV.Examples.MeasAdder.Ancilla.lean:870` consumes it.

  **(2) THE RELEASE-TO-SLOT MAP REVERSED, AND THIS FILE IS THE ONE THAT SEES IT.**
  `gidneyMeasReverse` allocates slots in TIME order now
  (`GidneyPrograms.lean`: `Last[n-1, cb]`, interior trip `k` at `[n-2-k, cb+1+k]`,
  `First[(cb+n)-1]`), and each release cell writes the slot `v "cb"` it is HANDED rather than
  `cb + i` with `i` its own index.  ⇒ **slot `cb + k` is written by cell `n − 1 − k`**, the reverse
  of before, and `Circ.measSlots` is ASCENDING where it was DESCENDING.
  * `wMLast` / `wMInt` / `wMFirst` and `sMLast` / `sMInt` / `sMFirst` take the SLOT, not a base and
    a cell index; `wRevSeg` / `sRevSeg` supply `cb+1+m` at trip `m`; `wAll` / `sAll` end in
    `wMFirst (cb+j+1)` / `sMFirst (cb+j+1)`.  The SET and the LENGTH are unchanged, which is why
    `measAdder_R_space_holds` and `measAdder_R_space_split_holds` are unmoved in content.
  * ★ **AND THE ORDER IS NOW PINNED, WHICH IT WAS NOT BEFORE.**  `sAll_eq_map_range` gives
    `sAll cb j = (List.range (j+2)).map (cb + ·)` and `measAdder_measSlots_ascending` lifts it to
    the program.  The root recorded that "nothing in §1–§6 pins which carry lands in which slot";
    this is that clause, and it lives in the SPACE column where the record ledger is.
    `sAll_is_not_the_old_descending_order` refutes the pre-reversal list at the program's own base.
  * ⚠ The QUBIT column did NOT move: `Circ.qubitWires` drops `.measure`'s record index, so `qRel`,
    `qMLast`, `qMInt`, `qMFirst`, `qRevSeg`, `qAll` are byte-identical and every §Q1–§Q5 theorem is
    unchanged.  Only the three `_ql` elaboration rungs that had to name the loop's new argument
    expressions moved.

  ## ⚠⚠ 2026-08-18 — THE RECORD INDEX IS HONOURED, AND THREE CLAIMS IN THIS FILE CHANGED CONTENT

  `GateLangLower` no longer discards `Circ.measure`'s second index, so the release cell is
  `measANDNRelease r t c s` (FOUR arguments) and records into `s = cb + i` instead of aliasing its
  own carry `3i+2`.  `Circ.wires` and `Layering.opSupports` put QUBITS and RECORD SLOTS in ONE index
  space, so anything phrased on them over an UNCONSTRAINED `cb` had to be re-derived.  Nothing was
  weakened and nothing was dropped:
  * **`wAll_bnd` WAS FALSE AND IS RESTATED** (§W4).  It claimed `WBnd (wAll j) (3*(j+2))`; at
    `cb = 9`, `n = 3` the slot `11` is in `Circ.wires` and `11 ≥ 9`.  It is now stated against an
    arbitrary `B` dominating both columns, and the refutation of the old form is COMPILED at
    `wAll_records_escape_the_qubit_band` (§Q10).  `wAll_bnd_of_cb_small` recovers the old shape at
    exactly the `cb` where it is true.
  * **`sAll_carries` WAS FALSE AND IS RESTATED** (§Q8).  It said each record sits at its own carry
    (`s = 3*i+2`); the slots at `cb = 0`, `n = 2` are `[1,0]` and neither has that form.  It says
    `s = cb + i` now — the same "one record per cell, at that cell's own slot" content, on the index
    space the program writes.  `measAdder_R_space_split` (`MeasAdderResource.lean:601`) was restated
    first; this follows it.
  * **`measAdder_R_space_holds` MOVED FROM `Circ.wires` TO `qubitWires` + `measSlots`** — because
    the obligation itself did (`MeasAdder.lean:608`), and it grew from two conjuncts to five: the
    record band is now pinned two-sidedly AND write-once.  It is discharged at §Q8, not §W6, since
    it needs the `measSlots` column; §W6 says so in place.
  * **the `Circ.wires` ledger is KEPT, not deleted** — `measAdder_elab_wires` is still proved, now
    at `wAll (cbOf env) j`.  It is the honest statement about the merged index space; it is simply
    no longer the route to `hRspace`.
  * `qAll` and the whole qubit column did NOT move: `Circ.qubitWires` drops the record index, so
    seven entries per release before and after, same values, at every `cb`.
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
  ⇒ THE REPAIR IS PROVED — and, since 2026-08-16, LANDED IN `FormalRV/QParamSpec/MeasAdder.lean` §5a–§5c
  rather than declared here: `measAdder_N_false_at` IS the four-limb `n = 1` disjunction,
  `measAdder_N_refuted_holds` refutes all four, and `measAdderSpec` no longer takes `hNrefuted`.
  A replacement declared in THIS file could not fill a field of a record declared upstream of it.
  ⚠ NOTHING IS DROPPED SILENTLY: the two retired disjuncts are configurations the program
  SATISFIES; they survive as `measAdder_coherence_at_n2` / `measAdder_S_at_width_one` (positive
  properties, believed true, OPEN) and `measAdder_N_retired` still carries their disjunction.
-/
import FormalRV.Examples.MeasAdder.Depth
import FormalRV.Shor.Program.Elaborate
import FormalRV.Arithmetic.Adder.Gidney
import FormalRV.Arithmetic.RippleCarryAdder.ClassicalBridge.InputEval
import FormalRV.Core.GateDecompositions
import FormalRV.Verifier.ProofGate
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Examples.MeasAdder.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.Programs (measAdder)
open FormalRV.BQAlgo (adder_input_F adder_input_F_at_read_idx adder_input_F_at_target_idx
  adder_input_F_at_carry_idx gidney_target_val_testBit)
open FormalRV.QParam.ExH (circDepth opWires)
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)

/-! ## §W1. THE WIRE LISTS, IN CLOSED FORM

⚠⚠ **2026-08-18 — `wRel` GAINED THE RECORD SLOT, AND SO DID EVERY LIST BUILT ON IT.**  The release
cell is `measANDNRelease r t c s` now (`GidneyPrograms.lean:145`): the `measure`'s second index and
the `cif`'s index are the RECORD SLOT `s = cb + i`, not the carry `c = 3i+2`.  `Circ.wires` returns
BOTH indices of `.measure` and the condition index of `.cif` (`GateLang.lean:1238-1239`), so the
third, fourth and fifth entries of `wRel` used to be `3i+2` only because the slot ALIASED the carry.
They are `s` now.  Everything downstream of the release — `wMLast`, `wMInt`, `wMFirst`, `wRevSeg`,
`wAll` — therefore carries `cb`.  The forward pass and the cascade measure nothing and are
UNCHANGED.

⚠⚠ **2026-08-19 — AND THE SLOT IS NO LONGER A FUNCTION OF THE CELL INDEX.**  `gidneyMeasReverse`
hands each cell the slot it is to write (`Last ← cb`, interior trip `m ← cb+1+m`, `First ← cb+n-1`)
and the cell records into the `v "cb"` it receives.  `wMLast` / `wMInt` / `wMFirst` therefore take
the SLOT `s` and the cell index `i` as INDEPENDENT arguments — writing `wRel (cb+i) i` again would
re-assert the allocation the program-layer fix reversed. -/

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

/-- `s` is the slot the cell is HANDED; `i` is the cell index.  At the shipped allocation this cell
runs FIRST in the reverse pass (`i = n-1`) and is handed the BOTTOM slot `s = cb`. -/
def wMLast (s i : Nat) : List Nat := [3*(i-1)+2, 3*i+2] ++ wRel s i

/-- Trip `m` of the reverse loop: cell `j - m`, slot `cb + 1 + m`. -/
def wMInt (s i : Nat) : List Nat :=
  [3*i+2, 3*(i+1)+1, 3*i+2, 3*(i+1), 3*(i-1)+2, 3*i+2] ++ wRel s i

/-- Cell `0`, which runs LAST and is handed the TOP slot `cb + n - 1`. -/
def wMFirst (s : Nat) : List Nat := [2, 4, 2, 3] ++ wRel s 0

def wRevSeg (cb j : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => wRevSeg cb j m ++ wMInt (cb+1+m) (j - m)

def wAll (cb j : Nat) : List Nat :=
  (wFwd j ++ wLast (j+1))
    ++ (wCas (j+2) ++ (wMLast cb (j+1) ++ (wRevSeg cb j j ++ wMFirst (cb+j+1))))

/-! ## §W2. THE COMPOSITION RULES -/

def WirL (env : VarEnv) (aenv : ArrEnv) (c : Circ) (L : List Nat) : Prop :=
  Circ.wires env aenv c = L

theorem WirL_seq {env : VarEnv} {aenv : ArrEnv} {a b : Circ} {La Lb : List Nat}
    (ha : WirL env aenv a La) (hb : WirL env aenv b Lb) :
    WirL env aenv (a ⨾ b) (La ++ Lb) := by
  show Circ.wires env aenv a ++ Circ.wires env aenv b = La ++ Lb
  rw [ha, hb]

theorem WirL_skip {env : VarEnv} {aenv : ArrEnv} : WirL env aenv Circ.skip [] := rfl

/-- ★ **`WirL` IS AN INSTANCE OF THE ONE TRAVERSAL** (`FormalRV/QParamSpec/Core/Ledger.lean`). -/
def wirLLedger (env : VarEnv) (aenv : ArrEnv) : FormalRV.QParamSpec.Core.Ledger (List Nat) :=
  FormalRV.QParamSpec.Core.Ledger.ofList (WirL env aenv) WirL_skip (fun ha hb => WirL_seq ha hb)

private theorem wl_elab_ite_pos {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = true) {L : List Nat}
    (ha : WirL lenv aenv (elabAt genv aenv f eenv a) L) :
    WirL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_pos (Q := fun c => WirL lenv aenv c L) genv aenv f eenv a b hp ha

private theorem wl_elab_ite_neg {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = false) {L : List Nat}
    (hbb : WirL lenv aenv (elabAt genv aenv f eenv b) L) :
    WirL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_neg (Q := fun c => WirL lenv aenv c L) genv aenv f eenv a b hp hbb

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

/-! ## §W3. THE PER-GADGET WIRE LEDGER -/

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

/-- ★ **THE RELEASE CELL'S `Circ.wires`, WITH THE RECORD SLOT VISIBLE.**  ⚠ `s` is a FOURTH
argument now and it is genuinely read here: `Circ.wires` returns both indices of `.measure` and the
`.cif` condition, so three of the nine entries are `s`.  Nine entries before, nine after — but three
of them changed VALUE from `3i+2` to `cb+i`. -/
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

/-- ⚠ 2026-08-19 — the second argument is a SLOT, not a base: the cell records into the `v "cb"`
it is handed, so the conclusion is `wMLast s i` with `s` and `i` INDEPENDENT.  It used to be
`wMLast cb i` = `… ++ wRel (cb+i) i`, which asserted the cell-index allocation. -/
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

/-- ⚠ 2026-08-18 — this used to be stated at an ARBITRARY argument list, because `cb` was a
parameter the body never mentioned.  The body mentions it now (`measANDNRelease n0 n1 n2 (v "cb")`),
so the statement has to say WHICH argument is passed.  ⚠ 2026-08-19 — and that argument is the TOP
slot `cb + n − 1`, not the base: this cell runs LAST in the reverse pass. -/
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

/-- ⚠⚠ **2026-08-19 — THE LOOP'S SECOND ARGUMENT IS NO LONGER `cb`.**  `gidneyMeasReverse` hands
trip `k` the slot `cb+1+k` and hands `gidneyMeasFirstRev` the slot `(cb+n)-1`; only
`gidneyMeasLastRev` still receives the bare base, and that is now the BOTTOM slot rather than an
origin the callee offsets from.  The `show`s below name those three expressions, so a further
re-allocation cannot pass silently. -/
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

/-- ⚠⚠ **2026-08-19 — THE `show` NAMES THE ARGUMENT LIST THE PROGRAM ACTUALLY PASSES.**
`MeasAdderLegacy.prog`'s `params` lost `cb`, so `measAdder` is
`Circ.call "gidneyAddMeasured" [.var "n", .mul (.lit 3) (.var "n")] MapExpr.idM`.  The old `show`
named `GExpr.var "cb"` and stopped type-checking the moment the program moved — which is exactly the
loud failure a PIN is for.  `hcb` names the same expression, so `measAdder_elab_wires` discharges it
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

/-! ## §W4. THE UPPER BOUND — `wAll cb j` lives under `max (3(j+2)) (cb+(j+2))`

⚠⚠ **2026-08-18 — `wAll_bnd`'s OLD BOUND `3(j+2)` IS FALSE, AND THE STATEMENT IS CHANGED, NOT
WEAKENED.**  `Circ.wires` puts QUBITS and RECORD SLOTS in ONE index space, and the release now
records into `cb + i` with `cb` UNCONSTRAINED by `measAdder_W`.  At `cb = 37`, `j = 0` the list
contains `37` and `38`, which are not `< 3·2 = 6`.  ⇒ the bound is now stated against an ARBITRARY
`B` dominating BOTH columns (`3(j+2) ≤ B` and `cb+(j+2) ≤ B`), which is strictly more informative
than a single constant: it says exactly which two numbers the footprint is controlled by.  The
`3(j+2)` form is recovered verbatim at `cb + (j+2) ≤ 3(j+2)` — e.g. at `cb = 0`, every `j`. -/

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

/-- ⚠ 2026-08-19 — `m ≤ j` IS A NEW HYPOTHESIS AND IT IS LOAD-BEARING.  Trip `m` writes slot
`cb+1+m`, which GROWS with `m`; under the old cell-index allocation the slot was `cb+(j-m)`, capped
by `cb+j` at every `m`, so no bound on `m` was needed.  The segment is only ever used at `m = j`. -/
theorem wRevSeg_bnd (cb j : Nat) : ∀ (m B : Nat), m ≤ j → 3*j+4 < B → cb + j < B →
    WBnd (wRevSeg cb j m) B := by
  intro m
  induction m with
  | zero => intro B _ _ _ w hw; exact absurd hw (by simp [wRevSeg])
  | succ k ih =>
      intro B hm h hs
      exact WBnd_append (ih B (by omega) h hs)
        (wMInt_bnd (cb+1+k) (j - k) B (by omega) (by omega))

/-- ★ The two-column bound.  `hq` controls the QUBIT column (`[0, 3n)`) and `hs` the RECORD column
(`[cb, cb+n)`); `Circ.wires` merges them, so a single number can only be an upper bound of both. -/
theorem wAll_bnd (cb j B : Nat) (hq : 3 * (j+2) ≤ B) (hs : cb + (j+2) ≤ B) :
    WBnd (wAll cb j) B :=
  WBnd_append
    (WBnd_append (wFwd_bnd j _ (by omega)) (wLast_bnd (j+1) _ (by omega)))
    (WBnd_append (wCas_bnd (j+2) _ (fun k hk => by omega))
      (WBnd_append (wMLast_bnd cb (j+1) _ (by omega) (by omega))
        (WBnd_append (wRevSeg_bnd cb j j _ (Nat.le_refl j) (by omega) (by omega))
          (wMFirst_bnd (cb+j+1) _ (by omega) (by omega)))))

/-- …and the shape the OLD `wAll_bnd` claimed, now correctly conditioned: it holds exactly when the
record band fits under the qubit band, e.g. at `cb = 0`.

⚠⚠ **2026-08-19 — AND THE SHIPPED PROGRAM IS NEVER IN THAT HYPOTHESIS.**  `cbOf env = 3 * nOf env`
since `cb` left `params`, so the hypothesis reads `3(j+2) + (j+2) ≤ 3(j+2)` and is FALSE at every
`j`.  This is therefore a fact about the LIST FUNCTION `wAll` at a base the program cannot have —
it is kept because it records what the old, false `wAll_bnd` was true of, and it is labelled here
rather than left to look like a statement about `measAdder`.  The unreachability is COMPILED, not
asserted, at `wAll_bnd_of_cb_small_excludes_the_program`. -/
theorem wAll_bnd_of_cb_small (cb j : Nat) (h : cb + (j+2) ≤ 3 * (j+2)) :
    WBnd (wAll cb j) (3 * (j+2)) :=
  wAll_bnd cb j _ (Nat.le_refl _) h

/-- ⚠ The hypothesis of `wAll_bnd_of_cb_small` at the program's OWN record base `cb = 3n`. -/
theorem wAll_bnd_of_cb_small_excludes_the_program (j : Nat) :
    ¬ (3 * (j+2) + (j+2) ≤ 3 * (j+2)) := by omega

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

/-- ★ The lower bound is UNCHANGED by the record repair, and that is the point: the qubit column is
still exactly `[0, 3(j+2))`, because the release still TOUCHES its carry — it merely records the
outcome somewhere else. -/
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

/-- ★★ **THE RECORD BASE ITSELF IS IN `Circ.wires`, AT EVERY `cb` AND EVERY WIDTH.**  The cell that
runs FIRST in the reverse pass (`gidneyMeasLastRev`, index `j+1`) is handed the BOTTOM slot `cb`, so
`cb` appears in `wRel cb (j+1)`.  This is the parametric engine of §Q10's negative control: it needs
no named `cb` and no named width. -/
theorem cb_mem_wAll (cb j : Nat) : cb ∈ wAll cb j := by
  show cb ∈ (wFwd j ++ wLast (j+1)) ++
    (wCas (j+2) ++ (wMLast cb (j+1) ++ (wRevSeg cb j j ++ wMFirst (cb+j+1))))
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  show cb ∈ [3*(j+1-1)+2, 3*(j+1)+2] ++ wRel cb (j+1)
  exact List.mem_append_right _ (by simp [wRel])

/-! ## §W6. `hRspace` — DISCHARGED, BUT NOT HERE ANY MORE

⚠⚠ **2026-08-18 — `measAdder_R_space` IS NO LONGER A CLAIM ABOUT `Circ.wires`, SO THIS SECTION
CANNOT CLOSE IT.**  The obligation was restated upstream (`MeasAdder.lean:608`) onto TWO index
spaces — `Circ.qubitWires` (exactly `[0, 3n)`) and `Circ.measSlots` (exactly `[cb, cb+n)`, with `n`
writes) — because the merged `Circ.wires` form is FALSE at `cb = 37`, `n = 2`.  The `wl` ledger
above is kept and repaired (it is the honest statement about `Circ.wires`, `wAll_bnd` and all), but
it is no longer the route to `hRspace`.

⇒ `measAdder_R_space_holds` is discharged in §Q8, from `qAll_*` and `sAll_*`, because it needs BOTH
columns.  It is not weakened and nothing about it is deferred: only its position moved. -/


/-! ## §N0. `hNmoves` — AN INSTANCE OF `hS`, AS A DERIVATION -/

/-- ★ **THE ENCODER IS `false` ABOVE ITS OWN BAND.**  At `k ≥ 3n` the `decide (k/3 < n)` guard is
`false` in both non-carry arms, so nothing outside `[0, 3n)` is set.  ⇒ since `3n ≤ cbOf env`
(`FormalRV.Examples.MeasAdder.Spec.measAdder_recSep`) the encoder satisfies the RECORD contract for free, which is what
makes `Encodes`'s sixth clause a real hypothesis rather than one that excludes the canonical input.

⚠⚠ **2026-08-19 — THE PROOF IS DELETED; THIS IS NOW A ONE-LINE BRIDGE.**  The root landed
`FormalRV.Examples.MeasAdder.Spec.adder_input_F_eq_false_of_band_le` with the IDENTICAL statement (it needs the same fact
for `measAdder_Encodes_at_the_encoder`), so re-proving it here would be a second rail on a fact
about `RippleCarryAdderSpec`'s encoder.  The NAME is kept because `FormalRV.Examples.MeasAdder.Ancilla.lean:870`
consumes it; the CONTENT is now upstream's, by definition identical. -/
theorem adder_input_F_above_band (n a b k : Nat) (hk : 3 * n ≤ k) :
    adder_input_F n a b k = false :=
  adder_input_F_eq_false_of_band_le n a b k hk

/-- The `1 + 1` input satisfies the spec's own precondition, at every `W`-admitted width.
⚠ 2026-08-18: `Encodes` grew the record contract, so this needed the record base as well as the
width — `hcb : 3n ≤ cb`, then `measAdder_W`'s separation clause.
⚠⚠ **2026-08-19 — `hcb` IS DELETED, NOT SILENTLY DISCHARGED.**  `cb` left `params` and the base is
`3n`, so `3 * nOf env ≤ cbOf env` is `FormalRV.Examples.MeasAdder.Spec.measAdder_recSep`: an unconditional theorem, true at
EVERY environment.  Carrying it as a hypothesis would be a clause no caller can violate — the shape
the root deleted from `measAdder_W` — so it is obtained from the theorem inside the proof instead.
⚠ The arity change is deliberate: a caller that still passes a separation proof fails LOUDLY. -/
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
  · exact fun i _ => adder_input_F_above_band _ _ _ _ (by omega)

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
  -- ⚠ 2026-08-19: this used to read `encodes_one_one env hn hw.2.2.1`.  `measAdder_W`'s arity went
  -- 4 → 3 when the separation conjunct became `measAdder_recSep`, so `hw.2.2.1` is now a DIFFERENT
  -- conjunct (`cbOf env + nOf env ≤ dim`) and the old call failed to type-check — the loud failure
  -- the arity change was made for.  `encodes_one_one` no longer takes the separation at all.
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

⇒ The repair has been LANDED where the record is.  `FormalRV/QParamSpec/MeasAdder.lean` §5a–§5c carries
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

/-! ## §N4/§N5. THE RECORD, WITH THE REPAIRED `N` — MOVED TO §Q9

⚠ Both record applications take `measAdder_R_space_holds`, which now needs the `Circ.measSlots`
column and therefore cannot be stated before §Q7.  They are UNCHANGED in content and sit at the
foot of the file, at §Q9. -/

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

/-- ★ **`QubL` IS AN INSTANCE OF THE ONE TRAVERSAL** (`FormalRV/QParamSpec/Core/Ledger.lean`). -/
def qubLLedger (env : VarEnv) (aenv : ArrEnv) : FormalRV.QParamSpec.Core.Ledger (List Nat) :=
  FormalRV.QParamSpec.Core.Ledger.ofList (QubL env aenv) QubL_skip (fun ha hb => QubL_seq ha hb)

private theorem ql_elab_ite_pos {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = true) {L : List Nat}
    (ha : QubL lenv aenv (elabAt genv aenv f eenv a) L) :
    QubL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_pos (Q := fun c => QubL lenv aenv c L) genv aenv f eenv a b hp ha

private theorem ql_elab_ite_neg {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = false) {L : List Nat}
    (hbb : QubL lenv aenv (elabAt genv aenv f eenv b) L) :
    QubL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_neg (Q := fun c => QubL lenv aenv c L) genv aenv f eenv a b hp hbb

theorem QubL_unrollAsc (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (F : Nat → List Nat) (hg : ∀ k, QubL env aenv (g k) (F k))
    (G : Nat → List Nat) (h0 : G 0 = []) (hs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, QubL env aenv (FormalRV.QParam.unrollAsc g m) (G m) :=
  fun m => (qubLLedger env aenv).unrollAsc F G h0 hs m (fun k _ => hg k)

theorem QubL_unrollAsc_head_rest (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (L0 : List Nat) (F : Nat → List Nat)
    (h0 : QubL env aenv (g 0) L0) (hs : ∀ k, QubL env aenv (g (k+1)) (F k))
    (G : Nat → List Nat) (hG0 : G 0 = L0) (hGs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, QubL env aenv (FormalRV.QParam.unrollAsc g (m+1)) (G m) :=
  fun m => (qubLLedger env aenv).unrollAsc_head_rest L0 F G hG0 hGs m h0 (fun k _ => hs k)

/-! ## §Q3. THE PER-GADGET WIRE LEDGER -/

theorem gidneyFirst_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (mp : MapExpr) (hm : mp.isId = true) :
    QubL lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args mp)) qFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show QubL lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args mp)) qFirst
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody]
  rfl

theorem gidneyInterior_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i) :
    QubL lenv aenv (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" [iE] mp))
      (qInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyInterior_defines
  show QubL lenv aenv (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" [iE] mp))
    (qInt i)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 4) eenv hfind [iE] hm, hparams, hbody]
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody]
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show QubL lenv aenv (FormalRV.QParam.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)) (qCas nv)
  rw [Nat.sub_zero, hnE]
  refine QubL_unrollAsc lenv aenv (fun k => [3*k, 3*k+1])
    (fun k => ?_) qCas rfl (fun _ => rfl) nv
  rw [show (0:Nat) + k = k from Nat.zero_add k]
  rfl

/-- ★ **THE RECORD SLOT IS INVISIBLE HERE, AND THAT IS THE CONTENT.**  `s` is a fourth argument of
the cell now, but `Circ.qubitWires` drops `.measure`'s second index and `.cif`'s condition, so
`qRel` did NOT move: seven entries, same seven values, at every `cb`.  ⚠ `s` still has to appear in
the STATEMENT — the old one named `c` in the slot position and no longer matches the program. -/
theorem release_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c s : GExpr) (i : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) :
    QubL lenv aenv (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c s ⨾ Circ.cif s
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c)))) (qRel i) := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  show Circ.qubitWires lenv aenv _ = qRel i
  simp [Circ.qubitWires, qRel, hr, ht, hc, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H,
    FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X,
    FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz]
  and_intros <;> rfl

theorem gidneyMeasLastRev_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) (hi0 : i ≠ 0) :
    QubL lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
      (qMLast i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show QubL lenv aenv
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) (qMLast i)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 9 = f+8+1 from rfl]
  refine QubL_seq (La := [3*(i-1)+2, 3*i+2]) (Lb := qRel i)
    (ql_elab_ite_pos eenv lenv (f+7) _ _ _ ?_ rfl)
    (release_elab_ql eenv lenv f _ _ _ _ i rfl rfl rfl)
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 11 = f+8+1+1+1 from rfl]
  exact QubL_seq (La := [3*i+2, 3*(i+1)+1]) rfl
    (QubL_seq (La := [3*i+2, 3*(i+1)]) rfl
      (QubL_seq (La := [3*(i-1)+2, 3*i+2]) rfl
        (release_elab_ql eenv lenv f _ _ _ _ i rfl rfl rfl)))

theorem gidneyMeasFirstRev_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (mp : MapExpr) (hm : mp.isId = true) :
    QubL lenv aenv (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args mp))
      qMFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show QubL lenv aenv
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" args mp)) qMFirst
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  exact QubL_seq (La := [2, 4]) rfl
    (QubL_seq (La := [2, 3]) rfl
      (release_elab_ql eenv lenv f _ _ _ _ 0 rfl rfl rfl))

theorem gidneyForwardProp_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1) :
    QubL lenv aenv (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] mp))
      (qFwd j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show QubL lenv aenv
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] mp)) (qFwd j)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show QubL lenv aenv (FormalRV.QParam.unrollAsc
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  have hloop :
      QubL lenv aenv
        (elabAt genv aenv (f + 13) eenv
          (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
            (Circ.call "gidneyMeasInteriorRev"
              [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
               GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1)) (.var "k")]
              MapExpr.idM))) (qRevSeg j j) := by
    rw [show f + 13 = f+12+1 from rfl, FormalRV.QParam.elab_forRange, hnE]
    show QubL lenv aenv (FormalRV.QParam.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1)) (.var "k")] MapExpr.idM))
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

/-- ★ **THE QUBIT COLUMN IS BLIND TO THE RECORD BASE, AND THIS IS WHERE THAT IS VISIBLE.**  The
`show` had to move with the program (`[.var "n", .mul (.lit 3) (.var "n")]`), but `qAll j` did NOT
gain a `cb`: `Circ.qubitWires` drops `.measure`'s record index and `.cif`'s condition, so the whole
§Q1–§Q5 ledger is byte-identical before and after both 2026-08-19 program changes. -/
theorem measAdderProg_elab_ql {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2) :
    QubL lenv aenv (elabAt genv aenv (f + 19) eenv measAdder) (qAll j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show QubL lenv aenv (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")]
      MapExpr.idM)) (qAll j)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact QubL_seq (gidneyForward_elab_ql eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn)
    (QubL_seq (finalCxCascade_elab_ql eenv lenv (f+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn)
      (gidneyMeasReverse_elab_ql eenv lenv f (GExpr.var "n")
        (GExpr.mul (GExpr.lit 3) (GExpr.var "n")) MapExpr.idM rfl j hn))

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

/-! ## §Q6. THE RECORD COLUMN — `Circ.measSlots`

⚠⚠ **2026-08-18 — THE SLOT LIST MOVED FROM `3i+2` TO `cb+i`, AND SO DID THESE DEFINITIONS.**  Each
list used to be the CARRY WIRE the cell measures, which was right only while the lowering discarded
`Circ.measure`'s record index and the release aliased its record onto that carry.  The lowering
honours the index and `measANDNRelease r t c s` records into `s = cb + i` (`GidneyPrograms.lean:145`,
`:241-268`), so the cell at `i` owns slot `cb + i` and the first cell owns `cb`.
⚠⚠⚠ **2026-08-19 — THE ALLOCATION REVERSED, AND EVERY LIST BELOW IS RE-DERIVED FROM THE SHIPPED
`gidneyMeasReverse`.**  Slots are allocated in TIME order now: the caller hands
`gidneyMeasLastRev` the slot `cb`, interior trip `k` the slot `cb+1+k`, and `gidneyMeasFirstRev` the
slot `(cb+n)-1`; each cell records into the `v "cb"` it RECEIVES.  ⇒ `Circ.measSlots` in program
order is **ASCENDING `[cb, cb+n)`**, and slot `cb+k` carries the outcome of cell `n−1−k`.
⚠ **THE OLD MEASUREMENTS IN THIS SECTION WERE STALE AND ARE REPLACED.**  It recorded
`[0,0]`, `[1,0]`, `[2,1,0]`, `[3,2,1,0]`, `[4,3,2,1,0]` at `cb = 0`, `n = 1…5` — DESCENDING.  Those
numbers were taken at a `cb` that was still a free parameter; both the direction and the base have
moved.  RE-MEASURED on the shipped `elabProg` at `[("n", n)]`, where `cbOf = 3n`:

  `n = 1 → [3, 3]`   `n = 2 → [6, 7]`   `n = 3 → [9, 10, 11]`   `n = 4 → [12, 13, 14, 15]`

i.e. `[3n, 4n)` ascending for `n ≥ 2`, and length `2` at `n = 1` because both releases are handed
slot `cb = 3` (the double write, which is why `2 ≤ n` is load-bearing on this column too).

★ The lists take the SLOT, not a base and a cell index, for the same reason `wM*` do: writing
`sMInt cb i = [cb + i]` again would re-assert the allocation the program-layer fix reversed, and it
would be WRONG rather than merely stale — trip `m` writes `cb+1+m` while its cell index is `j-m`. -/

def sRel (s : Nat) : List Nat := [s]
def sMLast (s : Nat) : List Nat := [s]
def sMInt (s : Nat) : List Nat := [s]
def sMFirst (s : Nat) : List Nat := [s]

/-- ⚠ `j` is GONE from the recursion, and that is the change: the slot a trip writes is a function
of the TRIP INDEX (`cb+1+m`), no longer of the cell index (`cb+(j-m)`). -/
def sRevSeg (cb : Nat) : Nat -> List Nat
  | 0 => []
  | m+1 => sRevSeg cb m ++ sMInt (cb + 1 + m)

def sAll (cb j : Nat) : List Nat := sMLast cb ++ (sRevSeg cb j ++ sMFirst (cb + j + 1))

theorem sRevSeg_length (cb : Nat) : forall m, (sRevSeg cb m).length = m := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      show (sRevSeg cb k ++ sMInt (cb + 1 + k)).length = k + 1
      rw [List.length_append, ih]
      rfl

theorem mem_sRevSeg (cb : Nat) : forall (m : Nat), forall s, s ∈ sRevSeg cb m ->
    ∃ t, t < m ∧ s = cb + 1 + t := by
  intro m
  induction m with
  | zero => intro s hs; exact absurd hs (by simp [sRevSeg])
  | succ k ih =>
      intro s hs
      replace hs : s ∈ sRevSeg cb k ++ sMInt (cb + 1 + k) := hs
      rcases List.mem_append.mp hs with h | h
      · obtain ⟨t, ht, hts⟩ := ih s h
        exact ⟨t, by omega, hts⟩
      · refine ⟨k, by omega, ?_⟩
        simpa [sMInt] using h

/-- ★ The converse membership rung — needed for the SURJECTIVITY half of the record band, which the
`3i+2` form never had to supply. -/
theorem mem_sRevSeg_of (cb : Nat) : forall (m t : Nat), t < m ->
    cb + 1 + t ∈ sRevSeg cb m := by
  intro m
  induction m with
  | zero => intro t ht; exact absurd ht (Nat.not_lt_zero t)
  | succ k ih =>
      intro t ht
      show cb + 1 + t ∈ sRevSeg cb k ++ sMInt (cb + 1 + k)
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
      · exact List.mem_append_left _ (ih t h)
      · exact List.mem_append_right _ (by simp [sMInt])

/-! ### §Q6b. THE ORDER, PINNED — the clause the spec did not have

★★★ The root recorded, correctly, that nothing in `MeasAdder.lean` §1–§6 pins WHICH carry's outcome
lands in WHICH slot: `bandMix` is a symmetric mixture over the slot SET, and `Encodes`' sixth
clause, `A2`'s precondition and `measAdder_R_space`'s membership pair are all `∀`s over the band.
That is the honest reading of the `S`/`A` column — and it means a re-reversal of the allocation
would move NOTHING there.  The RECORD column is where such a clause belongs, so here it is: a
POSITIONAL closed form, from which the set and the length statements below both follow, and which a
set-valued or length-valued guard cannot see. -/

theorem sRevSeg_eq_map (cb : Nat) :
    ∀ m, sRevSeg cb m = (List.range m).map (fun k => cb + 1 + k) := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      show sRevSeg cb k ++ sMInt (cb + 1 + k) = _
      rw [ih, List.range_succ, List.map_append]
      rfl

theorem sAll_succ (cb t : Nat) : sAll cb (t+1) = sAll cb t ++ [cb + t + 2] := by
  show sMLast cb ++ ((sRevSeg cb t ++ sMInt (cb + 1 + t)) ++ sMFirst (cb + (t+1) + 1))
      = (sMLast cb ++ (sRevSeg cb t ++ sMFirst (cb + t + 1))) ++ [cb + t + 2]
  simp [sMLast, sMInt, sMFirst, show cb + 1 + t = cb + t + 1 from by omega,
    show cb + (t+1) + 1 = cb + t + 2 from by omega]

/-- ★★★ **THE RECORD IS `[cb, cb+n)` IN PROGRAM ORDER, ASCENDING.**  This is strictly stronger than
`sAll_length` + `sAll_band` + `mem_sAll` together: those three fix the SET and the COUNT, and are
invariant under every permutation of the record — including the very reversal that landed on
2026-08-19.  This one fixes the POSITION.  ⇒ the pre-reversal allocation is refuted by it
(`sAll_is_not_the_old_descending_order`), which no set-valued statement can do. -/
theorem sAll_eq_map_range (cb j : Nat) :
    sAll cb j = (List.range (j+2)).map (fun k => cb + k) := by
  induction j with
  | zero => rfl
  | succ t ih =>
      rw [sAll_succ, ih, show t + 1 + 2 = (t+2) + 1 from rfl, List.range_succ, List.map_append]
      -- ★ two `range_succ` peels: the goal is `map f (range (t+1)) ++ [f (t+1), f (t+2)]` against
      --   `map f (range (t+3))`, so the ONE remaining append has to be split as well.
      simp [List.range_succ, List.map_append]
      omega


/-! ## §Q7. THE RECORD LEDGER — `Circ.measSlots` on the elaborate -/

def SloL (env : VarEnv) (aenv : ArrEnv) (c : Circ) (L : List Nat) : Prop :=
  Circ.measSlots c env aenv = L

theorem SloL_seq {env : VarEnv} {aenv : ArrEnv} {a b : Circ} {La Lb : List Nat}
    (ha : SloL env aenv a La) (hb : SloL env aenv b Lb) :
    SloL env aenv (a ⨾ b) (La ++ Lb) := by
  show Circ.measSlots a env aenv ++ Circ.measSlots b env aenv = La ++ Lb
  rw [ha, hb]

theorem SloL_skip {env : VarEnv} {aenv : ArrEnv} : SloL env aenv Circ.skip [] := rfl

/-- ★ **`SloL` IS AN INSTANCE OF THE ONE TRAVERSAL** (`FormalRV/QParamSpec/Core/Ledger.lean`). -/
def sloLLedger (env : VarEnv) (aenv : ArrEnv) : FormalRV.QParamSpec.Core.Ledger (List Nat) :=
  FormalRV.QParamSpec.Core.Ledger.ofList (SloL env aenv) SloL_skip (fun ha hb => SloL_seq ha hb)

private theorem sl_elab_ite_pos {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = true) {L : List Nat}
    (ha : SloL lenv aenv (elabAt genv aenv f eenv a) L) :
    SloL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_pos (Q := fun c => SloL lenv aenv c L) genv aenv f eenv a b hp ha

private theorem sl_elab_ite_any {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ)
    (ha : SloL lenv aenv (elabAt genv aenv f eenv a) [])
    (hb : SloL lenv aenv (elabAt genv aenv f eenv b) []) :
    SloL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) [] :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_any (Q := fun c => SloL lenv aenv c []) genv aenv f eenv p a b ha hb

private theorem sl_elab_ite_neg {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = false) {L : List Nat}
    (hbb : SloL lenv aenv (elabAt genv aenv f eenv b) L) :
    SloL lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_neg (Q := fun c => SloL lenv aenv c L) genv aenv f eenv a b hp hbb

theorem SloL_unrollAsc (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (F : Nat → List Nat) (hg : ∀ k, SloL env aenv (g k) (F k))
    (G : Nat → List Nat) (h0 : G 0 = []) (hs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, SloL env aenv (FormalRV.QParam.unrollAsc g m) (G m) :=
  fun m => (sloLLedger env aenv).unrollAsc F G h0 hs m (fun k _ => hg k)

theorem SloL_unrollAsc_head_rest (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (L0 : List Nat) (F : Nat → List Nat)
    (h0 : SloL env aenv (g 0) L0) (hs : ∀ k, SloL env aenv (g (k+1)) (F k))
    (G : Nat → List Nat) (hG0 : G 0 = L0) (hGs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, SloL env aenv (FormalRV.QParam.unrollAsc g (m+1)) (G m) :=
  fun m => (sloLLedger env aenv).unrollAsc_head_rest L0 F G hG0 hGs m h0 (fun k _ => hs k)

def sNone : Nat → List Nat
  | 0 => []
  | m+1 => sNone m ++ []

theorem gidneyFirst_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (mp : MapExpr) (hm : mp.isId = true) :
    SloL lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args mp)) [] := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show SloL lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args mp)) []
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody]
  rfl

theorem gidneyInterior_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) :
    SloL lenv aenv (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" [iE] mp)) [] := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyInterior_defines
  show SloL lenv aenv (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" [iE] mp)) []
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 4) eenv hfind [iE] hm, hparams, hbody]
  rfl

theorem gidneyLast_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) :
    SloL lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" [iE] mp)) [] := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyLast_defines
  show SloL lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" [iE] mp)) []
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody,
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show SloL lenv aenv (FormalRV.QParam.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)) (sNone nv)
  rw [Nat.sub_zero, hnE]
  refine SloL_unrollAsc lenv aenv (fun _ => []) (fun k => ?_) sNone rfl (fun _ => rfl) nv
  rfl

/-- ★ **THE CELL WRITES EXACTLY ONE SLOT, AND IT IS THE `measure`'s SECOND INDEX.**  ⚠ The
hypothesis is now on `s`, not on `c`: `Circ.measSlots` reads ONLY `.measure`'s record index, so the
carry `3i+2` is irrelevant to this column and does not appear in the statement at all. -/
theorem release_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c s : GExpr)
    (sv : Nat) (hs : s.eval eenv aenv = sv) :
    SloL lenv aenv (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c s ⨾ Circ.cif s
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c)))) (sRel sv) := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  show Circ.measSlots _ lenv aenv = sRel sv
  simp [Circ.measSlots, sRel, hs, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H,
    FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X,
    FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz]
  rfl

/-- ⚠ 2026-08-19 — `i` NO LONGER APPEARS IN THE CONCLUSION.  The cell writes the slot it is handed,
so its own index is irrelevant to this column; `hi` survives only because the body still needs the
cell index for its `ite` guard and its qubit indices. -/
theorem gidneyMeasLastRev_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE sE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i s : Nat)
    (hi : iE.eval eenv aenv = i) (hs : sE.eval eenv aenv = s) :
    SloL lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, sE] mp))
      (sMLast s) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show SloL lenv aenv
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, sE] mp)) (sMLast s)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [iE, sE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hs, show f + 9 = f+8+1 from rfl]
  exact SloL_seq (La := []) (Lb := sRel s)
    (sl_elab_ite_any eenv lenv (f+7) _ _ _ rfl rfl)
    (release_elab_sl eenv lenv f _ _ _ _ s rfl)

theorem gidneyMeasInteriorRev_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE sE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i s : Nat)
    (hi : iE.eval eenv aenv = i) (hs : sE.eval eenv aenv = s) :
    SloL lenv aenv
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, sE] mp))
      (sMInt s) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasInteriorRev_defines
  show SloL lenv aenv
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, sE] mp))
    (sMInt s)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 11) eenv hfind [iE, sE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hs, show f + 11 = f+8+1+1+1 from rfl]
  exact SloL_seq (La := []) rfl
    (SloL_seq (La := []) rfl
      (SloL_seq (La := []) rfl
        (release_elab_sl eenv lenv f _ _ _ _ s rfl)))

/-- ⚠ 2026-08-18 — an ARBITRARY argument list no longer works: the body reads `v "cb"` as the
record slot, so the statement must say which argument is passed.  ⚠ 2026-08-19 — and that argument
is `(cb+n)-1`, the TOP slot: this cell runs LAST in the reverse pass. -/
theorem gidneyMeasFirstRev_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (sE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (s : Nat)
    (hs : sE.eval eenv aenv = s) :
    SloL lenv aenv (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" [sE] mp))
      (sMFirst s) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasFirstRev_defines
  show SloL lenv aenv
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" [sE] mp)) (sMFirst s)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 10) eenv hfind [sE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hs, show f + 10 = f+8+1+1 from rfl]
  exact SloL_seq (La := []) rfl
    (SloL_seq (La := []) rfl
      (release_elab_sl eenv lenv f _ _ _ _ s rfl))

theorem gidneyForwardProp_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1) :
    SloL lenv aenv (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] mp))
      (sNone j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show SloL lenv aenv
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] mp)) (sNone j)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show SloL lenv aenv (FormalRV.QParam.unrollAsc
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine SloL_seq (gidneyForwardProp_elab_sl eenv lenv f _ _ rfl j ?_)
    (gidneyLast_elab_sl eenv lenv (f+4) _ _ rfl)
  show nE.eval eenv aenv - 1 = j + 1
  rw [hnE]; omega

/-- ⚠⚠ **THE ALLOCATION IS VISIBLE HERE AND NOWHERE ELSE.**  `sMLast cb` first, trip `m` at
`cb+1+m`, `sMFirst (cb+j+1)` last — three different expressions, so the reversal cannot be
reintroduced without this statement changing. -/
theorem gidneyMeasReverse_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j cb : Nat)
    (hnE : nE.eval eenv aenv = j + 2) (hcb : cbE.eval eenv aenv = cb) :
    SloL lenv aenv (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
      (sMLast cb ++ (sRevSeg cb j ++ sMFirst (cb + j + 1))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show SloL lenv aenv
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
    (sMLast cb ++ (sRevSeg cb j ++ sMFirst (cb + j + 1)))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  have hloop :
      SloL lenv aenv
        (elabAt genv aenv (f + 13) eenv
          (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
            (Circ.call "gidneyMeasInteriorRev"
              [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
               GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1)) (.var "k")]
              MapExpr.idM))) (sRevSeg cb j) := by
    rw [show f + 13 = f+12+1 from rfl, FormalRV.QParam.elab_forRange, hnE, hcb]
    show SloL lenv aenv (FormalRV.QParam.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit cb) (.lit 1)) (.var "k")] MapExpr.idM))
        (j + 2 - 2 - 0)) (sRevSeg cb j)
    rw [show j + 2 - 2 - 0 = j from by omega]
    refine SloL_unrollAsc lenv aenv (fun k => sMInt (cb + 1 + k)) (fun k => ?_)
      (sRevSeg cb) rfl (fun _ => rfl) j
    refine gidneyMeasInteriorRev_elab_sl _ lenv f _ _ _ rfl (j - k) (cb + 1 + k) ?_ ?_
    · show j + 2 - 2 - (0 + k) = j - k
      omega
    · show cb + 1 + (0 + k) = cb + 1 + k
      omega
  refine SloL_seq (gidneyMeasLastRev_elab_sl eenv lenv (f+4) _ _ _ rfl (j+1) cb ?_ hcb)
    (SloL_seq hloop (gidneyMeasFirstRev_elab_sl eenv lenv (f+2) _ _ rfl (cb + j + 1) ?_))
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega
  · show cbE.eval eenv aenv + nE.eval eenv aenv - 1 = cb + j + 1
    rw [hnE, hcb]; omega

theorem measAdderProg_elab_sl {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j cb : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2)
    (hcb : (GExpr.mul (GExpr.lit 3) (GExpr.var "n")).eval eenv aenv = cb) :
    SloL lenv aenv (elabAt genv aenv (f + 19) eenv measAdder)
      ((sNone j ++ []) ++ (sNone (j+2) ++ sAll cb j)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show SloL lenv aenv (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")]
      MapExpr.idM))
    ((sNone j ++ []) ++ (sNone (j+2) ++ sAll cb j))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact SloL_seq (gidneyForward_elab_sl eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn)
    (SloL_seq (finalCxCascade_elab_sl eenv lenv (f+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn)
      (gidneyMeasReverse_elab_sl eenv lenv f (GExpr.var "n")
        (GExpr.mul (GExpr.lit 3) (GExpr.var "n")) MapExpr.idM rfl j cb hn hcb))

theorem sNone_eq_nil : ∀ m, sNone m = [] := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih => show sNone k ++ [] = []; rw [ih]; rfl

theorem measAdder_elab_measSlots (env : VarEnv) (j : Nat) (hj : nOf env = j + 2) :
    Circ.measSlots (elabProg env) env [] = sAll (cbOf env) j := by
  have h := measAdderProg_elab_sl env env 5 j (cbOf env) hj rfl
  show Circ.measSlots (elabProg env) env [] = _
  rw [show Circ.measSlots (elabProg env) env []
        = (sNone j ++ []) ++ (sNone (j+2) ++ sAll (cbOf env) j) from h,
    sNone_eq_nil, sNone_eq_nil]
  rfl

/-! ## §Q8. `measAdder_R_space` AND `measAdder_R_space_split`, DISCHARGED -/

theorem sAll_length (cb j : Nat) : (sAll cb j).length = j + 2 := by
  show (sMLast cb ++ (sRevSeg cb j ++ sMFirst (cb + j + 1))).length = j + 2
  rw [List.length_append, List.length_append, sRevSeg_length]
  simp only [sMLast, sMFirst, List.length_cons, List.length_nil]
  omega

/-- ⚠⚠ **THE CLAIM CHANGED, AND IT HAD TO.**  This rung used to read `∃ i, i < n ∧ s = 3*i + 2` —
"each record sits AT its own carry wire" — which held only while the record index was DISCARDED by
the lowering.  Measured on the shipped program at `cb = 0`, `n = 2` the slots are `[1, 0]` and
NEITHER is of the form `3i+2`, so the old form is REFUTED, not merely unproved.  The content is
preserved exactly — one record per cell, at that cell's own slot — on the index space the program
actually writes: `s = cb + i`.  `measAdder_R_space_split` (`MeasAdderResource.lean:601`) was
restated first; this follows it.

⚠ 2026-08-19 — the CLAIM is unchanged and the WITNESSES are reversed: the head slot is now `i = 0`
(`gidneyMeasLastRev`, cell `j+1`) and the last is `i = j+1` (`gidneyMeasFirstRev`, cell `0`), where
they used to be `j+1` and `0` respectively.  ⚠⚠ **AND THAT IS EXACTLY WHY THIS THEOREM CANNOT BE
THE ORDER CLAUSE**: it is an `∃ i`, so it is satisfied by any bijection between cells and slots.
`sAll_eq_map_range` (§Q6b) is the statement that sees the reversal. -/
theorem sAll_carries (cb j : Nat) : ∀ s ∈ sAll cb j, ∃ i, i < j + 2 ∧ s = cb + i := by
  intro s hs
  replace hs : s ∈ sMLast cb ++ (sRevSeg cb j ++ sMFirst (cb + j + 1)) := hs
  rcases List.mem_append.mp hs with h | h
  · exact ⟨0, by omega, by have : s = cb := by simpa [sMLast] using h
                           omega⟩
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨t, ht, hts⟩ := mem_sRevSeg cb j s h
      exact ⟨1 + t, by omega, by omega⟩
    · exact ⟨j+1, by omega, by have : s = cb + j + 1 := by simpa [sMFirst] using h
                               omega⟩

/-- ★ The record band, as an interval — the form `measAdder_R_space`'s fourth conjunct asks for. -/
theorem sAll_band (cb j : Nat) : ∀ s ∈ sAll cb j, cb ≤ s ∧ s < cb + (j + 2) := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := sAll_carries cb j s hs
  exact ⟨by omega, by omega⟩

/-- ★ …and the OTHER side of it: every slot of `[cb, cb+n)` is really written.  With `sAll_length`
this is what makes the record column two-sided AND write-once — `n` writes covering `n` distinct
slots. -/
theorem mem_sAll (cb j : Nat) : ∀ k, k < j + 2 → cb + k ∈ sAll cb j := by
  intro k hk
  show cb + k ∈ sMLast cb ++ (sRevSeg cb j ++ sMFirst (cb + j + 1))
  by_cases h0 : k = 0
  · -- slot `cb`, written by the cell that measures FIRST (`gidneyMeasLastRev`, index `j+1`)
    have he : cb + k = cb := by omega
    exact List.mem_append_left _ (by rw [he]; simp [sMLast])
  · refine List.mem_append_right _ ?_
    by_cases h1 : k = j + 1
    · -- slot `cb+n-1`, written by the cell that measures LAST (`gidneyMeasFirstRev`, index `0`)
      have he : cb + k = cb + j + 1 := by omega
      exact List.mem_append_right _ (by rw [he]; simp [sMFirst])
    · -- an interior slot, written by reverse-loop trip `k - 1`
      refine List.mem_append_left _ ?_
      have he : cb + 1 + (k - 1) = cb + k := by omega
      have := mem_sRevSeg_of cb j (k - 1) (by omega)
      rw [he] at this
      exact this

/-- ★★★ **`hRspace`, DISCHARGED ON BOTH INDEX SPACES.**  Two-sided on the QUBIT column (`qAll_bnd`
/ `qAll_lower`: exactly `[0, 3n)`) and three-clause on the RECORD column (`sAll_length` /
`sAll_band` / `mem_sAll`: `n` writes, all inside `[cb, cb+n)`, covering all of it).  ⚠ The old
proof was `⟨wAll_bnd j, wAll_lower j⟩` on `Circ.wires`; that obligation is gone because it was
FALSE — see §W6. -/
theorem measAdder_R_space_holds : measAdder_R_space := by
  intro dim env hw
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by have := ((measAdder_W_eq dim env).mp hw).1; omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [measAdder_elab_qubitWires env j hj, hj]; exact qAll_bnd j
  · rw [measAdder_elab_qubitWires env j hj, hj]; exact qAll_lower j
  · rw [measAdder_elab_measSlots env j hj, hj]; exact sAll_length (cbOf env) j
  · rw [measAdder_elab_measSlots env j hj, hj]; exact sAll_band (cbOf env) j
  · rw [measAdder_elab_measSlots env j hj, hj]; exact mem_sAll (cbOf env) j

/-! ### §Q8b. THE ORDER CLAUSE, ON THE PROGRAM

★★★ `measAdder_R_space` and `measAdder_R_space_split` pin the record's SET, its COUNT and its
band — and nothing else.  Both are invariant under every permutation of the record, so both were
UNMOVED by the 2026-08-19 re-allocation, exactly as `MeasAdder.lean`'s header says.  The two
theorems below are the missing clause, and they are ∀-parametric in `env` rather than a `#guard`. -/

/-- ★★★ **`Circ.measSlots` IS `[cb, cb+n)` IN PROGRAM ORDER — ASCENDING, AT EVERY ADMITTED
WIDTH.**  Position `k` of the list is slot `cbOf env + k`, and position `k` is the `k`-th
measurement IN TIME, so this says: **the `k`-th release writes slot `cb + k`.**  Combined with the
reverse pass's own order (`gidneyMeasLastRev` first, cell `n−1`; `gidneyMeasFirstRev` last, cell
`0`), it is the compiled form of "slot `cb + k` carries the outcome of cell `n − 1 − k`". -/
theorem measAdder_measSlots_ascending (env : VarEnv) (j : Nat) (hj : nOf env = j + 2) :
    Circ.measSlots (elabProg env) env []
      = (List.range (nOf env)).map (fun k => cbOf env + k) := by
  rw [measAdder_elab_measSlots env j hj, hj, sAll_eq_map_range]

/-- ⚠⚠ **AND THE PRE-REVERSAL LIST IS REFUTED, AT THE PROGRAM'S OWN BASE.**  Before 2026-08-19 each
release wrote the slot named by its OWN cell index, so `Circ.measSlots` came out DESCENDING —
MEASURED then as `[11, 10, 9]` at `n = 3`.  At `n = 3` the base is `cbOf = 3n = 9`, so `sAll 9 1` is
the shipped record and `[11, 10, 9]` is the shipped record's old value; they are different lists.
★ ATTRIBUTABLE: this cannot pass for an unrelated reason, because `sAll 9 1` and `[11,10,9]` have
the same LENGTH and the same ELEMENT SET — only the order differs.  ⇒ every set-valued or
length-valued guard on this column is blind to it, which is why the order clause had to be added.
⚠ No `decide`: the positive value is `rfl` on the ledger and the disequality is `simp`. -/
theorem sAll_at_the_program_base_n_three : sAll 9 1 = [9, 10, 11] := rfl

theorem sAll_is_not_the_old_descending_order : sAll 9 1 ≠ [11, 10, 9] := by
  rw [sAll_at_the_program_base_n_three]
  simp

theorem measAdder_R_space_split_holds : measAdder_R_space_split := by
  intro dim env hw
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by have := ((measAdder_W_eq dim env).mp hw).1; omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [measAdder_elab_qubitWires env j hj, hj]; exact qAll_bnd j
  · rw [measAdder_elab_qubitWires env j hj, hj]; exact qAll_lower j
  · rw [measAdder_elab_measSlots env j hj, hj]; exact sAll_length (cbOf env) j
  · rw [measAdder_elab_measSlots env j hj, hj]; exact sAll_carries (cbOf env) j

/-! ## §Q9. THE RECORD, WITH THE REPAIRED `N` — MeasAdder IS 8 OF 10

★★ Routed through `measAdderSpec` itself since 2026-08-16, instead of re-spelling the ten fields
here.  Re-spelling them is what let the repaired `N` sit in a SECOND record the rest of the suite
never consumed; there is one record now, and this is an application of it.
⚠ 2026-08-18: these two moved down from §N4/§N5 — `measAdder_R_space_holds` needs the
`Circ.measSlots` column above and can no longer be stated before it. -/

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

/-- ★★★ **`hNrefuted` IS GONE FROM THIS SIGNATURE, 2026-08-16.**  It used to be the third
hypothesis here and it was UNSATISFIABLE against the shipped `N_false_at`; the field is now
discharged inside `measAdderSpec` by `measAdder_N_refuted_holds`, against the REPAIRED
`N_false_at`.  TWO hypotheses are left — `hS` and `hA` — and both are the semantic column. -/
noncomputable def measAdderSpec_sixSlotsFilled
    (hS : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (hA : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env) :
    GadgetSpec :=
  measAdderSpec_fiveSlotsFilled hS hA measAdder_R_space_holds (measAdder_N_moves_of_S hS)

/-! ## §Q10. THE NEGATIVE CONTROL FOR §W4's RESTATEMENT

⚠⚠ **2026-08-19 — THIS SECTION'S MEASUREMENTS WERE TAKEN AT BASES THE PROGRAM NO LONGER HAS, AND
THEY ARE REPLACED RATHER THAN PATCHED.**  The list read

* `Circ.measSlots` = `[10,9,8,7]` at `n = 4, cb = 7`; `[1,0]` at `n = 2, cb = 0`; `[0,0]` at
  `n = 1, cb = 0`; `= sAll 37 3` at `n = 5, cb = 37`;
* `Circ.wires = wAll cb j` and `Circ.qubitWires = qAll j` at `(n,cb) = (3,9)` and `(5,0)`;
* `(wAll 9 1).all (· < 3·3)` false, `(wAll 9 1).all (· < max (3·3) (9+3))` true.

Every `cb ≠ 3n` entry is now UNREACHABLE by `measAdder` (`cbOf env = 3 * nOf env`), and every slot
list is DESCENDING where the program is now ASCENDING.  ⇒ RE-MEASURED on the shipped `elabProg` at
`[("n", n)]`, where `cbOf = 3n`: `Circ.measSlots` = `[3,3]` / `[6,7]` / `[9,10,11]` /
`[12,13,14,15]` at `n = 1,2,3,4`; `Circ.wires ≠ ⊆ [0,3n)` at every `n ∈ {2,…,8}` (`n = 2` gives
`[0..7]`); `Circ.qubitWires` exactly `[0,3n)` two-sidedly at `n ∈ {2,…,8}` and NOT at `n = 1`.

★ **AND THE CONTROL IS NOW PARAMETRIC, NOT A POINT.**  `cb = 9`, `j = 1` was chosen when `cb` was
free; at the shipped program it happens to BE the program's own base at `n = 3` (`3n = 9`).  The
one-point form is kept verbatim below — the history matters — and
`measAdder_wires_escape_the_qubit_band` states the same refutation at EVERY `W`-admitted width, on
`Circ.wires` of the actual `elabProg`, which is strictly stronger than the old single point. -/

/-- ⚠⚠ **THE `3(j+2)` BOUND ON `Circ.wires` IS REFUTED, AT A NAMED POINT.**  At `cb = 9`, `n = 3`
the reverse pass records into slots `9, 10, 11`, `Circ.wires` reports them alongside the qubits, and
`11 ≥ 3n = 9`.  So §W4's restatement is a correction of a FALSE claim, not a convenience: the old
`wAll_bnd (j) : WBnd (wAll j) (3*(j+2))` cannot be reinstated at any `cb`.
⚠ Attributable to the RECORD column alone — `qAll_bnd` still gives `[0, 3n)` at this same point.
⚠ 2026-08-19 — THE WITNESS `11` NOW SITS IN A DIFFERENT CELL.  It used to be `gidneyMeasLastRev`'s
slot (`cb + (n-1)`, cell `n-1`); under time-order allocation it is `gidneyMeasFirstRev`'s
(`cb + n - 1`, cell `0`).  Same number, same refutation, different writer — recorded because a
reader who assumed the old cell would look in the wrong branch of the proof. -/
theorem wAll_records_escape_the_qubit_band : ¬ WBnd (wAll 9 1) (3 * (1+2)) := by
  intro h
  have hm : (11:Nat) ∈ wAll 9 1 := by
    show (11:Nat) ∈ (wFwd 1 ++ wLast 2) ++ (wCas 3 ++ (wMLast 9 2 ++ (wRevSeg 9 1 1 ++ wMFirst 11)))
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ ?_)))
    show (11:Nat) ∈ [2, 4, 2, 3] ++ wRel 11 0
    exact List.mem_append_right _ (by simp [wRel])
  exact absurd (h 11 hm) (by omega)

/-- ★★★ **AND THE SAME REFUTATION ON THE PROGRAM, AT EVERY `W`-ADMITTED WIDTH.**  `cbOf env = 3n`
is itself in `Circ.wires` — it is the slot `gidneyMeasLastRev` is handed — and `3n < 3n` is false.
No named `cb`, no named width, no `#eval`: this is why `measAdder_R_space` HAD to leave `Circ.wires`
for the `qubitWires` / `measSlots` split (§W6), and it says so at every point rather than at one. -/
theorem measAdder_wires_escape_the_qubit_band (env : VarEnv) (hn : 2 ≤ nOf env) :
    ¬ (∀ w ∈ Circ.wires env [] (elabProg env), w < 3 * nOf env) := by
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  intro h
  have hmem : cbOf env ∈ Circ.wires env [] (elabProg env) := by
    rw [measAdder_elab_wires env j hj]; exact cb_mem_wAll _ _
  have hlt := h (cbOf env) hmem
  rw [cbOf_eq] at hlt
  omega

#print axioms wAll_records_escape_the_qubit_band
#verify_clean FormalRV.Examples.MeasAdder.Spec.wAll_records_escape_the_qubit_band

#print axioms measAdder_R_space_holds
#print axioms measAdder_N_moves_of_S
#print axioms measAdder_N_refuted'
#print axioms measAdderSpec_repairedN
#print axioms measAdderSpec_sixSlotsFilled

#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_elab_wires
#verify_clean FormalRV.Examples.MeasAdder.Spec.wAll_bnd
#verify_clean FormalRV.Examples.MeasAdder.Spec.wAll_lower
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_space_holds
#verify_clean FormalRV.Examples.MeasAdder.Spec.encodes_one_one
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_N_moves_of_S
#verify_clean FormalRV.Examples.MeasAdder.Spec.cx_out_of_band_target_is_proj0
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_cx24_at_dim3_is_proj0
#verify_clean FormalRV.Examples.MeasAdder.Spec.cx_out_of_band_target_acts_as_identity
#verify_clean FormalRV.Examples.MeasAdder.Spec.cx_out_of_band_channel_is_identity
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_N_refuted'
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderSpec_repairedN
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderSpec_sixSlotsFilled

#print axioms measAdder_elab_qubitWires
#print axioms measAdder_elab_measSlots
#print axioms measAdder_R_space_split_holds
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_elab_qubitWires
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_elab_measSlots
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_space_split_holds

-- ★ 2026-08-19 — the seven declarations the two program-layer changes added or made load-bearing.
#print axioms sAll_eq_map_range
#print axioms measAdder_measSlots_ascending
#print axioms measAdder_wires_escape_the_qubit_band
#verify_clean FormalRV.Examples.MeasAdder.Spec.sRevSeg_eq_map
#verify_clean FormalRV.Examples.MeasAdder.Spec.sAll_eq_map_range
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_measSlots_ascending
#verify_clean FormalRV.Examples.MeasAdder.Spec.sAll_is_not_the_old_descending_order
#verify_clean FormalRV.Examples.MeasAdder.Spec.cb_mem_wAll
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_wires_escape_the_qubit_band
#verify_clean FormalRV.Examples.MeasAdder.Spec.wAll_bnd_of_cb_small_excludes_the_program


end FormalRV.Examples.MeasAdder.Spec
