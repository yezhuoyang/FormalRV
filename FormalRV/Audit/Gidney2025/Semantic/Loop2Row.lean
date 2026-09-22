/-
  FormalRV.Audit.Gidney2025.Semantic.Loop2Row —
  **`gLoop2`: THE PARSE, AND THE REPAIR THAT HAD TO COME FIRST.**

  ## §0 WHAT THIS FILE IS FOR

  `gLoop2` is `for 0 ≤ u < D - cl: gLoop2Step(D-1-u, …, cb + u*(2D-2-u))`.  Closing its row needs
  three things, and this file starts with the one that had to be fixed before any proof could be
  attempted.

  ## §1 ⚠⚠ THE `requires` WAS MISSING THE RECORD/DATA SEPARATION — REPAIRED 2026-08-29

  `gLoop2` and `gUnloop2` stated only

      cb + (D-cl)*(D+cl-2) ≤ dim

  which bounds where the record band ENDS and says nothing about where it STARTS.  So
  `cb = dlogBase + 1` — TARGET BIT 0 of the very register the `ensures` describes — was admitted.

  ★ THIS IS A FALSE SPEC, NOT A MISSING HYPOTHESIS.  `ConstAdderMaps.overlap_refutes_the_ensures`
  proves that a released slot is a HALF-AND-HALF mixture and that NO basis projector fixes it, so
  under overlap the `ensures` cannot hold of any circuit.  Same defect as `gLoop2Step`'s, one level
  up, found the same way — by asking what `MxLC_gLoop2Step` demands (`dlogBase + (3m+12) ≤ cb`)
  and checking whether the block supplies it.

  ★ THE ADDED CLAUSE IS DERIVED, NOT GUESSED.  Trip `u` runs the step at `n = D-1-u`, needing
  `dlogBase + 3*(n+2) ≤ cb + u*(2D-2-u)`.  The tightest case is the FIRST trip (`u = 0`, widest
  `n`), so `dlogBase + 3*(D+2) ≤ cb` covers every trip — and it is exactly the gadget's declared
  `q:` width, so the record band starts above the whole register.

  §2 PINS the clause so the repair is machine-checked rather than trusted:
  `gL2_requires_has_six_conjuncts` goes red if the `.prog` drifts back.  ⚠ It is a COUNT, not a
  transcription -- the first attempt spelled the `SProp'` tree out by hand and did not match the
  parse at all.

  ## §V WHAT IS **NOT** HERE YET

  The row itself.  What remains is the loop lowering (an induction mirroring
  `Ex1_ParallelH.toBaseCom_unrollAsc_H`) and the per-trip ledger instance; the two generic pieces
  are already in place —

    * `Corpus.MxLCFold.MxLC_foldl` — the n-fold mixture ledger (`MxLC_seq'` gives only two), whose
      `Com` shape is definitionally `Elab.unrollAsc`'s;
    * `Loop2StepRow.l2sBoth_state_at` — the step's data map at ANY register width, which is what
      lets the loop compose at all: `gLoop2Step`'s own binder `∀ x < 2^(n+2)` is its OWN register's
      width, and the loop feeds it values from a wider one, so the step's ROW cannot be cited
      trip by trip.

  and the value side needs no new work — `pyLoop2At(k+1) = loop2Step(cl, md, pyLoop2At(k), D-1-k)`
  is already `MxLCFold.foldMap`'s recursion.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.Loop2StepRow
import FormalRV.QParamSpec.Basis.MxLCFold
-- ⚠ for `elab_call_lit_args`: a call's arguments may be replaced by their literalisation, which
-- is what lets the loop body (args mentioning `u`) meet `gLoop2Step_lower` (stated at literals).
-- The shared bridge avoids importing the resource derivation of `gOnePrime`.
import FormalRV.Audit.Gidney2025.Bindings.Elaboration

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop2Row

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisMxLCFold
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Gidney2025.ConstAdders (l2sCom1 l2sCom2 gLoop2Step_lower
  l2sMap1 l2sMap2 MxLC_gLoop2Step Frames_l2sMap1 Frames_l2sMap2)
open FormalRV.Examples.MeasAdder (MxLC)
open FormalRV.Examples.MeasAdder.Spec (Frames Frames_comp)
open FormalRV.QParam.ExE (comAsc elab_forRange_at toBaseCom_unrollAsc_lt)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets elab_call_lit_args)

/-! ## §2 THE PARSE, PINNED

⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean — the listing is not a Lean
dependency.  After editing `70_Gidney2025.prog`, change THIS file (not just `touch` it: lake hashes
content) or the constants below silently keep the OLD parse. -/

qparmspec_def gL2Row from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop2"
qparmspec_def gU2Row from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop2"

/-- The blocks these pins are about. -/
theorem gL2Row_names_its_unit : gL2Row.unit = "gLoop2" := rfl
theorem gU2Row_names_its_unit : gU2Row.unit = "gUnloop2" := rfl

/-- Leaves of the `∧` spine of a parsed proposition.  ⚠ Mirrors
`ResourceWitnessAdmissible.andLeaves`; kept local so this file does not pull the resource lane in
just to count conjuncts. -/
def andLeaves : SProp' → Nat
  | .and l r => andLeaves l + andLeaves r
  | _        => 1

/-- ★★★★★ **THE REPAIR LANDED — `gLoop2`'s `requires` GAINED ITS SEPARATION CLAUSE.**

Five conjuncts before (`2 ≤ cl`, `cl ≤ D`, `0 < modulus`, `modulus < 2^cl`, `cb + … ≤ dim`), six
after.  ⚠ THIS IS THE PIN THAT MAKES §1's REPAIR CHECKED: delete the clause from the `.prog` and
this `rfl` goes red, so the false spec cannot silently return.

★ A COUNT, NOT A TRANSCRIPTION.  The first attempt at this pin spelled out the whole `SProp'`
tree by hand and did NOT match the parse — the same trap as the `.qppm` flat-`app` defect.  The
parse is the authority; a pin must READ it, never restate it. -/
theorem gL2_requires_has_six_conjuncts : andLeaves gL2Row.requires = 6 := rfl

/-- ★ …and `gUnloop2`, which carried the identical defect: four conjuncts before, five after. -/
theorem gU2_requires_has_five_conjuncts : andLeaves gU2Row.requires = 5 := rfl

/-- ⚠⚠ **A CONTROL THAT REFUTED ITS OWN AUTHOR.**  This was first written as *"`gLoop2Step` has a
DIFFERENT count, so a copy-pasted pin between the blocks would fail"* — and `decide` proved that
FALSE: the step's repaired `requires` also has six conjuncts.  Recorded as the true statement,
with the warning it earned: **these two pins are NOT distinguished by their counts**, so a pin
copied from one block to the other would pass while checking nothing.  The unit names
(`gL2Row_names_its_unit`) are what keep them apart. -/
theorem step_and_loop_counts_coincide :
    andLeaves FormalRV.Audit.Gidney2025.Loop2StepRow.gL2SReq.requires
      = andLeaves gL2Row.requires := by decide

/-! ## §3 THE LOOP'S SHAPE, PINNED

The value side and the trip layout, so the induction in the next step has fixed targets. -/

/-- `gLoop2`'s binder is the artifact's own `∀ x0 < modulus * 2^(D-cl)`. -/
theorem gL2_binders :
    gL2Row.binders
      = [("x0", some ((SExpr.var "modulus").mul ((SExpr.lit 2).pow
          ((SExpr.var "D").sub (.var "cl")))))] := rfl

/-- ★ **THE TRIP WIDTHS SUM TO THE ARTIFACT'S RECORD-BAND OFFSET.**  Trip `u` writes `2m+3` slots
where `m = D-3-u` (`MxLC_gLoop2Step`'s width at `n = m+2 = D-1-u`), and the `.prog` places it at
`cb + u*(2D-2-u)`.  Those agree: `bandOffset` of the first `k` trips IS `k*(2D-2-k)`.

⚠ THE BOUND `k + 2 ≤ D` IS SHARP, NOT SLACK: at `k = D-1` trip `D-2` would have width
`2*(D-3-(D-2))+3`, whose `Nat` subtraction TRUNCATES to `3` instead of going negative, and the
identity fails (`D=5`: `18` vs `16`).  The first version asked `k + 3 ≤ D`, which is true but one
step short — it cannot reach `k = D-cl` at the artifact's smallest `cl`, so the full loop band
could not be identified with the block's declared record width.

⚠ This is the adjacency `MxLC_foldl` requires — proved here at the artifact's own layout rather
than assumed, and it is what makes the fold's record band the block's declared `(D-cl)*(D+cl-2)`. -/
theorem bandOffset_is_the_prog_layout (D : Nat) :
    ∀ k, k + 2 ≤ D →
      bandOffset (fun j => 2 * (D - 3 - j) + 3) k = k * (2 * D - 2 - k) := by
  intro k
  induction k with
  | zero => intro _; simp [bandOffset]
  | succ k ih =>
      intro hk
      rw [bandOffset_succ, ih (by omega)]
      -- clear the Nat subtractions before `ring`: `k + 4 ≤ D` gives `D = k + s + 4`
      obtain ⟨s, rfl⟩ : ∃ s, D = k + s + 3 := ⟨D - k - 3, by omega⟩
      have e1 : 2 * (k + s + 3) - 2 - k = k + 2 * s + 4 := by omega
      have e2 : 2 * (k + s + 3) - 2 - (k + 1) = k + 2 * s + 3 := by omega
      have e3 : (k + s + 3) - 3 - k = s := by omega
      rw [e1, e2, e3]
      ring

/-! ## §4 THE TRIP BODY, LOWERED

`gLoop2`'s body is `gLoop2Step(D-1-u, cl, modulus, dlogBase, cb + u*(2D-2-u))`, whose arguments
MENTION the loop variable.  `ConstAdders.gLoop2Step_lower` is stated at LITERAL arguments, and
`OnePrime.elab_call_lit_args` is the bridge: a call reads its arguments only through their
literalisation, so the two agree.

★ STATED AT SYMBOLIC ARGUMENT EXPRESSIONS WITH THEIR VALUES AS HYPOTHESES — the shape
`Resource/Adders.gLoop2Step_R_count_parsed_holds` already uses.  ⚠ That is not stylistic: the
first draft of this theorem SPELLED OUT the argument `GExpr`s and got the parenthesisation wrong
(`(u*(2D-2))-u` for `u*((2D-2)-u)`).  Taking the VALUES as hypotheses removes the chance to
mis-transcribe the artifact, and the caller discharges them at the real parse. -/

/-- ★★★★★★ **ONE TRIP OF `gLoop2` LOWERS TO THE STEP'S OWN `Com`.**

At argument expressions evaluating to `n = m+2`, `cl`, `modulus`, `dlogBase`, `cb`, the trip body
lowers to `l2sCom1 ⨾ l2sCom2` — exactly the `Com` `MxLC_gLoop2Step` is a ledger for, so the
per-trip ledger instance is immediate. -/
theorem l2Trip_lower (dim m cl modulus dlogBase cb F : Nat)
    (env venv : List (String × Nat))
    (nE clE mdE dbE cbE : GExpr)
    (hnE : nE.eval env [] = m + 2) (hclE : clE.eval env [] = cl)
    (hmdE : mdE.eval env [] = modulus) (hdbE : dbE.eval env [] = dlogBase)
    (hcbE : cbE.eval env [] = cb) :
    (elabAt gGadgets [] (F + 26) env
        (Circ.call "gLoop2Step" [nE, clE, mdE, dbE, cbE] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (l2sCom1 dim dlogBase m cl modulus cb)
          (l2sCom2 dim dlogBase m cl modulus cb)) := by
  rw [elab_call_lit_args
        (n := "gLoop2Step") (aenv := []) (f := F + 25) (env := env) rfl
        [nE, clE, mdE, dbE, cbE] rfl]
  simp only [List.map_cons, List.map_nil, hnE, hclE, hmdE, hdbE, hcbE]
  exact gLoop2Step_lower dim (m + 2) cl modulus dlogBase cb F env venv

/-! ## §5 ★★★★★★★ THE LOOP'S MIXTURE LEDGER

`MxLC_foldl` at `gLoop2`'s own layout.  Every ingredient is now shipped:

  * per-trip ledger  — `ConstAdders.MxLC_gLoop2Step` at `m = D-3-u`;
  * per-trip framing — `ConstAdders.Frames_l2sMap1/2` AT THE LOOP'S BASE (the extraction: `Frames`
    is antitone in its bound, so the trip-local facts do not transport upward);
  * the band layout  — §3's `bandOffset_is_the_prog_layout`.

★ AND THE RECORD WIDTHS CLOSE EXACTLY.  At the full trip count `n = D-cl`,

    bandOffset (l2W D) (D-cl) = (D-cl) * (2D-2-(D-cl)) = (D-cl) * (D+cl-2)

which is the block's OWN declared record width — so the fold's band IS the artifact's band, not a
bound that happens to fit. -/

/-- The per-trip record width: `MxLC_gLoop2Step`'s `2m+3` at `m = D-3-u`. -/
def l2W (D : Nat) : Nat → Nat := fun u => 2 * (D - 3 - u) + 3

/-- The per-trip bit-action: the step's two maps, composed. -/
noncomputable def l2F (dlogBase D cl modulus : Nat) : Nat → BasisFn → BasisFn :=
  fun u f => l2sMap2 dlogBase (D - 3 - u) cl modulus
    (l2sMap1 dlogBase (D - 3 - u) cl modulus f)

/-- The `Com` of the loop's first `n` trips, at the artifact's own record placement. -/
noncomputable def l2LoopCom (dim D cl modulus dlogBase cb : Nat) (n : Nat) : BaseCom dim :=
  (List.range n).foldl
    (fun acc u => Com.useq acc
      (Com.useq (l2sCom1 dim dlogBase (D - 3 - u) cl modulus (cb + bandOffset (l2W D) u))
                (l2sCom2 dim dlogBase (D - 3 - u) cl modulus (cb + bandOffset (l2W D) u))))
    Com.cskip

/-- ★ **THE TRIP BANDS ARE MONOTONE UP TO THE LOOP BOUND.**  `x * (2D-2-x)` is a downward parabola
peaking at `x = D-1`; the loop only ever reaches `x = D-cl ≤ D-2`, so it is increasing throughout.

⚠ Proved by DESTRUCTURING rather than by a parabola argument: with `D-cl = (k+1)+t` and
`2D-2 = (k+1)+t+s`, the claim reduces to `(k+1)*t ≤ t*s`, which needs only `k+1 ≤ s` — i.e.
`a + b ≤ 2D-2`, the statement that both trips sit left of the peak. -/
theorem l2_band_mono (D cl k : Nat) (hcl : 2 ≤ cl) (hclD : cl ≤ D)
    (hkle : k + 1 ≤ D - cl) :
    (k + 1) * (2 * D - 2 - (k + 1)) ≤ (D - cl) * (D + cl - 2) := by
  have hDcl : (D - cl) * (D + cl - 2) = (D - cl) * (2 * D - 2 - (D - cl)) := by
    congr 1; omega
  rw [hDcl]
  obtain ⟨t, ht⟩ : ∃ t, D - cl = (k + 1) + t := ⟨D - cl - (k + 1), by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, 2 * D - 2 = ((k + 1) + t) + s := ⟨2 * D - 2 - ((k + 1) + t), by omega⟩
  have has : k + 1 ≤ s := by omega
  rw [ht, hs]
  have e1 : (k + 1) + t + s - (k + 1) = t + s := by omega
  have e2 : (k + 1) + t + s - ((k + 1) + t) = s := by omega
  rw [e1, e2]
  have hkey : (k + 1) * t ≤ t * s := by
    calc (k + 1) * t ≤ s * t := Nat.mul_le_mul_right t has
      _ = t * s := Nat.mul_comm s t
  calc (k + 1) * (t + s) = (k + 1) * t + (k + 1) * s := by ring
    _ ≤ t * s + (k + 1) * s := Nat.add_le_add_right hkey _
    _ = ((k + 1) + t) * s := by ring

/-- ★★★★★★★ **`gLoop2`'s FIRST `n` TRIPS ARE A MIXTURE LEDGER.**

The loop's record band is `bandOffset (l2W D) n` at base `cb`, and its bit-action is the composed
`foldMap` — which is `pyLoop2At`'s recursion.

⚠ THE TRIP BOUND IS LOAD-BEARING: `n ≤ D - cl` is what keeps `D-3-u` from truncating, and it is
exactly the artifact's own loop bound. -/
theorem MxLC_gLoop2 (dim D cl modulus dlogBase cb : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb)
    (hdim : cb + (D - cl) * (D + cl - 2) ≤ dim) :
    ∀ n, n ≤ D - cl →
      MxLC dim cb (bandOffset (l2W D) n)
        (l2LoopCom dim D cl modulus dlogBase cb n)
        (foldMap (l2F dlogBase D cl modulus) n) := by
  intro n hn
  have hsepk : ∀ k, k < n → dlogBase + (3 * (D - 3 - k) + 12) ≤ cb := by
    intro k _
    have : D - 3 - k ≤ D - 3 := by omega
    omega
  have hfit : ∀ k, k < n →
      cb + bandOffset (l2W D) k + (2 * (D - 3 - k) + 3) ≤ dim := by
    intro k hk
    have hk3 : k + 3 ≤ D := by omega
    have hlay : bandOffset (l2W D) k = k * (2 * D - 2 - k) :=
      bandOffset_is_the_prog_layout D k (by omega)
    rw [hlay]
    have hstep : k * (2 * D - 2 - k) + (2 * (D - 3 - k) + 3)
        = (k + 1) * (2 * D - 2 - (k + 1)) := by
      obtain ⟨s, rfl⟩ : ∃ s, D = k + s + 3 := ⟨D - k - 3, by omega⟩
      have e1 : 2 * (k + s + 3) - 2 - k = k + 2 * s + 4 := by omega
      have e2 : 2 * (k + s + 3) - 2 - (k + 1) = k + 2 * s + 3 := by omega
      have e3 : (k + s + 3) - 3 - k = s := by omega
      rw [e1, e2, e3]; ring
    have hmono := l2_band_mono D cl k hcl hclD (by omega)
    omega
  unfold l2LoopCom
  refine MxLC_foldl cb cb
    (fun u => Com.useq (l2sCom1 dim dlogBase (D - 3 - u) cl modulus (cb + bandOffset (l2W D) u))
                       (l2sCom2 dim dlogBase (D - 3 - u) cl modulus (cb + bandOffset (l2W D) u)))
    (l2F dlogBase D cl modulus) (l2W D) (le_refl cb) n ?_ ?_
  · intro k hk
    exact Frames_comp cb (l2sMap1 dlogBase (D - 3 - k) cl modulus)
      (l2sMap2 dlogBase (D - 3 - k) cl modulus)
      (Frames_l2sMap1 dlogBase (D - 3 - k) cl modulus cb (hsepk k hk))
      (Frames_l2sMap2 dlogBase (D - 3 - k) cl modulus cb (hsepk k hk))
  · intro k hk
    exact MxLC_gLoop2Step dim (D - 3 - k) cl modulus dlogBase
      (cb + bandOffset (l2W D) k) (by have := hsepk k hk; omega) (hfit k hk)



/-! ## §5b ★★★★★★★ THE LOOP, LOWERED

§4 lowers ONE trip.  This lowers the loop: `gLoop2`'s call inlines to its `for` body
(`Elab.elab_call_idM`), the `for` elaborates to `unrollAsc` (`ExE.elab_forRange_at`), and the
unrolled shape lowers cell by cell (`ExE.toBaseCom_unrollAsc_lt`).

⚠ THE BOUNDED BRIDGE IS REQUIRED, NOT PREFERRED.  `toBaseCom_unrollAsc`'s `∀ k` asks for a lowering
at trips the loop never runs, and there is none: at `u ≥ D-1` the argument `(D-1)-u` `Nat`-truncates
to `0`, so the body at those indices is a different circuit.  `toBaseCom_unrollAsc_lt` (added for
this row) bounds the hypothesis by the artifact's own trip count.

★ THE BODY IS RESTATED IN A `show`, SO A MIS-TRANSCRIPTION CANNOT PASS.  The `GExpr`s below were
READ off the parse (`GadgetEnv.find gGadgets "gLoop2"`), not written from the `.prog` text — §4's
docstring records what happens when they are written by hand. -/

/-- The cell of `gLoop2`'s loop at trip `u`, at the artifact's own record placement. -/
noncomputable def l2Cell (dim D cl modulus dlogBase cb : Nat) (u : Nat) : BaseCom dim :=
  Com.useq (l2sCom1 dim dlogBase (D - 3 - u) cl modulus (cb + bandOffset (l2W D) u))
           (l2sCom2 dim dlogBase (D - 3 - u) cl modulus (cb + bandOffset (l2W D) u))

/-- §5's fold shape and the lowering's recursive shape are the same chain. -/
theorem l2LoopCom_eq_comAsc (dim D cl modulus dlogBase cb n : Nat) :
    l2LoopCom dim D cl modulus dlogBase cb n
      = comAsc (l2Cell dim D cl modulus dlogBase cb) n :=
  (comAsc_eq_foldl _ n).symm

/-- ★★★★★★★ **`gLoop2`'s CALL LOWERS TO THE CHAIN OF ITS OWN TRIPS.**

No unrolling: the trip count stays `D - cl`, and each cell is CITED through §4's `l2Trip_lower`,
which itself cites `gLoop2Step`. -/
theorem gLoop2_lower (dim D cl modulus dlogBase cb F : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D)
    (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 28) env
        (Circ.call "gLoop2"
          [GExpr.lit D, GExpr.lit cl, GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (comAsc (l2Cell dim D cl modulus dlogBase cb) (D - cl)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := gGadgets) (aenv := []) (f := F + 27) (env := env)
        (n := "gLoop2") (m := MapExpr.idM) (h := rfl)
        [GExpr.lit D, GExpr.lit cl, GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
        (hm := rfl)]
  show (elabAt gGadgets [] (F + 26 + 1) env
      (Circ.forRange "u" (GExpr.lit 0) ((GExpr.lit D).sub (GExpr.lit cl))
        (Circ.call "gLoop2Step"
          [((GExpr.lit D).sub (GExpr.lit 1)).sub (GExpr.var "u"), GExpr.lit cl,
           GExpr.lit modulus, GExpr.lit dlogBase,
           (GExpr.lit cb).add ((GExpr.var "u").mul
             ((((GExpr.lit 2).mul (GExpr.lit D)).sub (GExpr.lit 2)).sub (GExpr.var "u")))]
          MapExpr.idM))).toBaseCom [] dim venv 0 = _
  rw [elab_forRange_at gGadgets [] (F + 26) env "u" (GExpr.lit 0)
        ((GExpr.lit D).sub (GExpr.lit cl)) _ (D - cl) rfl]
  refine toBaseCom_unrollAsc_lt [] venv 0 _ (l2Cell dim D cl modulus dlogBase cb) (D - cl)
    (fun k hk => ?_)
  have hk3 : k + 3 ≤ D := by omega
  have hlay : bandOffset (l2W D) k = k * (2 * D - 2 - k) :=
    bandOffset_is_the_prog_layout D k (by omega)
  show (elabAt gGadgets [] (F + 26) (("u", (GExpr.lit 0).eval env [] + k) :: env)
      (Circ.call "gLoop2Step"
        [((GExpr.lit D).sub (GExpr.lit 1)).sub (GExpr.var "u"), GExpr.lit cl,
         GExpr.lit modulus, GExpr.lit dlogBase,
         (GExpr.lit cb).add ((GExpr.var "u").mul
           ((((GExpr.lit 2).mul (GExpr.lit D)).sub (GExpr.lit 2)).sub (GExpr.var "u")))]
        MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq
          (l2sCom1 dim dlogBase (D - 3 - k) cl modulus (cb + bandOffset (l2W D) k))
          (l2sCom2 dim dlogBase (D - 3 - k) cl modulus (cb + bandOffset (l2W D) k)))
  rw [hlay]
  exact l2Trip_lower dim (D - 3 - k) cl modulus dlogBase (cb + k * (2 * D - 2 - k)) F
    (("u", (GExpr.lit 0).eval env [] + k) :: env) venv _ _ _ _ _
    (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]; omega) rfl rfl rfl (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])

/-! ## §6 THE LOOP'S BAND IS THE BLOCK'S OWN RECORD WIDTH

§5 gives the ledger at `bandOffset (l2W D) n` for any `n ≤ D-cl`.  At the artifact's own trip count
that offset IS the block's declared record extent — so the row's band is the `.prog`'s band. -/

/-- ★★★★★ **THE FULL LOOP BAND `= (D-cl)*(D+cl-2)`.**  `gLoop2` runs `D-cl` trips and their widths
sum to VERBATIM the block's `ensures` record extent — not a bound that happens to contain it.

⚠ This is the statement that needed §3's bound weakened to `k+2 ≤ D`: at the artifact's smallest
`cl = 2` the full trip count is `k = D-2`, which the old `k+3 ≤ D` could not reach. -/
theorem l2_full_band_is_the_prog_record_width (D cl : Nat) (hcl : 2 ≤ cl) (hclD : cl ≤ D) :
    bandOffset (l2W D) (D - cl) = (D - cl) * (D + cl - 2) := by
  have hlay : bandOffset (l2W D) (D - cl) = (D - cl) * (2 * D - 2 - (D - cl)) :=
    bandOffset_is_the_prog_layout D (D - cl) (by omega)
  rw [hlay]
  congr 1
  omega

/-- ★★★★★★★ **`gLoop2` IS A MIXTURE LEDGER ON ITS DECLARED RECORD BAND.**

The whole loop — all `D-cl` trips, at the artifact's own record placement — is a mixture ledger of
width `(D-cl)*(D+cl-2)` at base `cb`, with bit-action the composed per-trip maps.

★ NOTHING HERE UNROLLS THE LOOP: the trips are cited through `MxLC_gLoop2Step`, one per index, and
the composition is `MxLC_foldl`'s induction. -/
theorem MxLC_gLoop2_full (dim D cl modulus dlogBase cb : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb)
    (hdim : cb + (D - cl) * (D + cl - 2) ≤ dim) :
    MxLC dim cb ((D - cl) * (D + cl - 2))
      (l2LoopCom dim D cl modulus dlogBase cb (D - cl))
      (foldMap (l2F dlogBase D cl modulus) (D - cl)) := by
  have h := MxLC_gLoop2 dim D cl modulus dlogBase cb hcl hclD hsep hdim (D - cl) (le_refl _)
  rwa [l2_full_band_is_the_prog_record_width D cl hcl hclD] at h


/-- ★★★★★★★★ **`gLoop2`, AS THE `.prog` WRITES IT, IS A MIXTURE LEDGER ON ITS DECLARED BAND.**

The two halves joined: §5b lowers the artifact's own call, §6 gives the ledger at the artifact's
own record width.  Anything that lowers `gLoop2` gets the ledger — the hypothesis `hC` is the
lowering itself, so a caller supplies whatever `Com` it actually obtained.

★ WHAT THIS IS NOT: it is not a statement about a hand-built circuit.  `C` is pinned to be what
`elabAt` produces from `Circ.call "gLoop2" …` against `gGadgets`, the environment parsed from
`70_Gidney2025.prog`.  And the trip count and record placement are the artifact's, not chosen. -/
theorem gLoop2_call_is_a_mixture_ledger (dim D cl modulus dlogBase cb F : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb)
    (hdim : cb + (D - cl) * (D + cl - 2) ≤ dim)
    (env venv : List (String × Nat)) (C : BaseCom dim)
    (hC : (elabAt gGadgets [] (F + 28) env
        (Circ.call "gLoop2"
          [GExpr.lit D, GExpr.lit cl, GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
          MapExpr.idM)).toBaseCom [] dim venv 0 = some C) :
    MxLC dim cb ((D - cl) * (D + cl - 2)) C (foldMap (l2F dlogBase D cl modulus) (D - cl)) := by
  rw [gLoop2_lower dim D cl modulus dlogBase cb F hcl hclD env venv] at hC
  rw [(Option.some.inj hC).symm, ← l2LoopCom_eq_comAsc]
  exact MxLC_gLoop2_full dim D cl modulus dlogBase cb hcl hclD hsep hdim

/-! ## §7 CONTROLS -/

/-- ⚠ CONTROL — **THE LAYOUT IDENTITY IS FALSE ONE STEP FURTHER OUT.**  At `D = 5`, `k = 4 = D-1`
the truncated width gives `18`, not `16`.  So §3's `k + 2 ≤ D` is SHARP, and a proof that reached
past it would be proving something untrue. -/
theorem layout_fails_past_the_bound :
    bandOffset (l2W 5) 4 ≠ 4 * (2 * 5 - 2 - 4) := by
  norm_num [bandOffset, l2W, Finset.sum_range_succ]

/-- ⚠ CONTROL — **THE TRIP WIDTHS STOP SHRINKING.**  `l2W 5` is `5, 5, 3, 3, 3, …`: past trip `D-3`
the `Nat` subtraction truncates instead of going negative, so `bandOffset` then grows without
bound.  That is exactly why `MxLC_gLoop2`'s `n ≤ D - cl` is load-bearing rather than cosmetic. -/
theorem l2W_truncates_past_the_loop_bound :
    l2W 5 2 = 3 ∧ l2W 5 3 = 3 ∧ l2W 5 4 = 3 := by
  refine ⟨rfl, rfl, rfl⟩

/-- ⚠ ANTI-VACUITY — **THE HYPOTHESIS BUNDLE IS SATISFIABLE.**  `D=6, cl=2, dlogBase=0, cb=24,
dim=48` meets every side condition of `MxLC_gLoop2_full` at once, so it is not a theorem about an
empty set of parameters. -/
theorem gLoop2_hypotheses_are_satisfiable :
    (2:Nat) ≤ 2 ∧ (2:Nat) ≤ 6 ∧ 0 + 3 * (6 + 2) ≤ 24 ∧ 24 + (6 - 2) * (6 + 2 - 2) ≤ 48 := by
  refine ⟨by omega, by omega, by omega, by omega⟩


/-- ⚠ CONTROL — **PAST THE TRIP BOUND THE BAND LEAVES THE BLOCK'S DECLARED RECORD.**  At `D=6,
`cl=2` the block declares `(D-cl)*(D+cl-2) = 24` slots, and the loop's `D-cl = 4` trips fill
EXACTLY that.  A fifth trip would put the band at `27` — three slots the artifact never declared.

★ So `n ≤ D - cl` is not an artifact of the proof: dropping it changes what is being claimed.  The
companion probe (statement with `hn` deleted) does not compile, and this is why. -/
theorem past_the_bound_the_band_overruns_the_record :
    bandOffset (l2W 6) 4 = (6 - 2) * (6 + 2 - 2) ∧ bandOffset (l2W 6) 5 = 27 := by
  constructor <;> norm_num [bandOffset, l2W, Finset.sum_range_succ]


/-- ⚠ ANTI-VACUITY — **`gLoop2_call_is_a_mixture_ledger`'s LOWERING HYPOTHESIS IS REACHABLE.**

An unsatisfiable hypothesis passes every gate, so the `hC` above has to be shown attainable.  It is:
§5b's `gLoop2_lower` discharges it outright, at the artifact's own call.  The ledger below is
therefore hypothesis-free apart from the block's own `requires` side conditions. -/
theorem gLoop2_ledger_holds_unconditionally (dim D cl modulus dlogBase cb F : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb)
    (hdim : cb + (D - cl) * (D + cl - 2) ≤ dim)
    (env venv : List (String × Nat)) :
    MxLC dim cb ((D - cl) * (D + cl - 2))
      (comAsc (l2Cell dim D cl modulus dlogBase cb) (D - cl))
      (foldMap (l2F dlogBase D cl modulus) (D - cl)) :=
  gLoop2_call_is_a_mixture_ledger dim D cl modulus dlogBase cb F hcl hclD hsep hdim env venv _
    (gLoop2_lower dim D cl modulus dlogBase cb F hcl hclD env venv)

end FormalRV.Audit.Gidney2025.Loop2Row
