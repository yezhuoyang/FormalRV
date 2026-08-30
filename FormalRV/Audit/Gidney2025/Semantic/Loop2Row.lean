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
import FormalRV.QParamSpec.Corpus.MxLCFold
-- ⚠ for `elab_call_lit_args`: a call's arguments may be replaced by their literalisation, which
-- is what lets the loop body (args mentioning `u`) meet `gLoop2Step_lower` (stated at literals).
-- It is generic `elabAt` plumbing that happens to live in the RESOURCE lane.
import FormalRV.Audit.Gidney2025.Resource.OnePrime

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop2Row

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.CorpusMxLCFold
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Gidney2025.ConstAdders (l2sCom1 l2sCom2 gLoop2Step_lower)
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

⚠ This is the adjacency `MxLC_foldl` requires — proved here at the artifact's own layout rather
than assumed, and it is what makes the fold's record band the block's declared `(D-cl)*(D+cl-2)`. -/
theorem bandOffset_is_the_prog_layout (D : Nat) :
    ∀ k, k + 3 ≤ D →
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

end FormalRV.Audit.Gidney2025.Loop2Row
