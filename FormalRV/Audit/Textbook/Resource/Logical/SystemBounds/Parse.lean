/-
  ★★★★★★ **THE PARSE-BOUND COST HANDLE OF VANILLA SHOR — §1 OF THE SYSTEM-BOUNDS LANE.**

  This is the FIRST file of `FormalRV/Audit/Textbook/SystemBounds/`, the lane that carries the
  two-sided runtime and qubit bounds for `Shor.prog` on two code architectures.  Everything
  downstream (`CostBounds`, `Exec`, `Surface`, `LP`, `Papers`) prices the object this file binds.

  ## WHAT THIS FILE READS — and why NOTHING here is a hand-written twin
  * `shProgC` — `prog_def shProgC from "FormalRV/Examples/Shor/Shor.prog"`
    (`Audit/Textbook/ProgramRow.lean:62`), the `program shor[q: rec + m, c: m]` block itself.
  * `shGadgets` — `prog_env shGadgets from "FormalRV/Examples/Shor/Shor.prog"`
    (`Audit/Textbook/Proof.lean:79`), the same file's 25 gadgets.
  * `shGadgetsV`, `shSlots`, `shAnc`, `shProgCtrlFree`, `shGadgetsCtl`
    (`Audit/Textbook/CtrlDescend.lean:50,59,64,93,96`) — the control-REMOVED program, which is what
    the PPM emitter actually sees, together with its closed gadget environment.
  * `shCons_decode` (`Audit/Textbook/RequiresDecode.lean:118`) — the artifact's own `requires`,
    read back as ℕ facts.  `ShorPt.legalAt` is EXACTLY that conclusion; it is never restated.

  ⚠⚠ **DELETING THE `prog_def` / `prog_env` BINDING MAKES EVERY THEOREM IN THIS FILE
  UNSTATABLE.**  `shCE`, `shCEfree`, `ShorPt.legalAt`, and every pin below mention `shProgC` /
  `shGadgets` / `shProgCtrlFree` / `shCons` by name; there is no Lean-side copy of the program, of
  its cost, or of its precondition anywhere in this lane.  That is CONTEXT non-negotiable #1 (the
  subject of a theorem must BE the parse), and it is the reason the numbers below cannot drift away
  from `Shor.prog` silently: change the artifact and these `rfl`/`decide` proofs fail.

  ## WHAT IS PROVED (kernel-checked; `#verify_clean` beside each headline)
  * `shCE_isSome` / `shCEfree_isSome` / `elimCtrl_isSome` / `ctlClose_isSome` — the four
    `Option`s this lane's handles are `getD`-projected from are all `some`, so no theorem below is
    a statement about a default value.
  * `shCE_witness` and its five projections — the control-FULL cost vector at `witnessPt`.
  * `shCE_cost?_witness` — the SAME numbers routed through `costSym_sound`
    (`Shor/Program/CostSym.lean:290`), i.e. stated about `Circ.cost?` of the PARSED, partially
    evaluated program, not merely about the symbolic expression.
  * `shCE_fuel_stable` / `shCE_fuel23_eq` — fuel is not a knob that changes the count.
  * `rot_is_phantom_witness` — the control-full `rot` column (20742) is an artefact of the ABC
    control decomposition; the emitted rotations are the IQFT ladder's 6.
  * `legalAt_of_holds` — legality is the parsed `requires`, and `witnessPt_legal` inhabits it.

  ## ⚠ ONE DEVIATION FROM THE DESIGN'S SPELLING
  `ShorPt`'s sixth field is `recWidth`, not `rec`: a field named `rec` clashes with the structure's
  own recursor and Lean refuses the declaration.  `ShorPt.env` still binds it to the artifact's key
  `"rec"`, so nothing about the parse changes — only the Lean-side accessor is `p.recWidth`.

  ## ANTI-VACUITY CONTROLS CARRIED HERE (design §H)
  CTRL-1 `elimCtrl_isSome` (the `.getD .skip` arm of `shProgCtrlFree` is unreachable);
  CTRL-2 `shCE_readsVar_rec` (the cost does not read `rec`, so the qubit summand must);
  CTRL-3 `legalAt_of_holds` (legality is tied to the PARSE, never restated in ℕ);
  CTRL-5 `rot_is_phantom_witness` (the two lowerings cannot be silently swapped);
  CTRL-8 `shCE_fuel_stable` (an under-fuelled `pevalAt` prices a plausible wrong number).

  ## HOW TO VERIFY
      LEAN_NUM_THREADS=1 lake build FormalRV.Audit.Vanilla.SystemBounds.Parse
  Expect exit 0 and `✓ … ACCEPTS` for every `#verify_clean` below.  `set_option maxRecDepth 100000`
  is required: the `decide`s run the parser's output through the kernel.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Textbook.Semantic.Composition.CtrlDescend
import FormalRV.Audit.Textbook.Semantic.Contracts.RequiresDecode
import FormalRV.Shor.Program.CostSym

namespace FormalRV.Audit.Vanilla.SystemBounds

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusShorRow
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode
open FormalRV.Audit.Vanilla.CtrlDescend
open FormalRV.Descent.CtrlGadget

set_option maxRecDepth 100000

/-! # §1a  THE TWO COST HANDLES, both bound to the parse -/

/-- **THE PARSE-BOUND COST HANDLE, control-FULL.**  `Circ.pevalAt` resolves the four gadget calls
of the `shor` program against the parsed environment `shGadgets`, and `Circ.costSym`
(`Shor/Program/CostSym.lean:155`) walks the result into a `CostExpr` — a cost SYMBOLIC in the
program's own parameters `m, bits, N, a, ainv`.  Fuel 24 is `Examples/Shor/GadgetSpec.lean`'s.

⚠ "control-full" means the `ctrl j:` wrapper of the modular-multiplication loop is still there, so
this handle prices the ABC decomposition of a controlled Toffoli (`xCtrlCost 3` = toff 6 + t 42 +
cliff 18 + rot 36).  What the PPM emitter sees is `shCEfree` below — see `rot_is_phantom_witness`. -/
def shCE : CostExpr :=
  (Circ.costSym (Circ.pevalAt shGadgets [] [] 24 shProgC)).getD (CostExpr.lit {})

/-- ★ the handle is not a default: the `Option` really is `some`. -/
theorem shCE_isSome :
    (Circ.costSym (Circ.pevalAt shGadgets [] [] 24 shProgC)).isSome = true := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_isSome

/-- ★ **[CTRL-1]** the control-elimination pass ACCEPTS the parsed program, so `shProgCtrlFree`'s
`.getD .skip` arm (`CtrlDescend.lean:64`) is unreachable — without this pin every `shCEfree`
statement below could be a statement about the empty circuit. -/
theorem elimCtrl_isSome : (elimCtrlG shSlots shAnc shProgC).isSome = true := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.elimCtrl_isSome

/-- ★ and the gadget environment the control-free program calls into really closes: `ctlClose`
returns `none` on ANY failure, so `isSome` is the whole claim (`CtrlDescend.lean:96`). -/
theorem ctlClose_isSome : (ctlClose shSlots shGadgetsV 64 ["modMulMCP"]).isSome = true := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.ctlClose_isSome

/-- **THE CONTROL-FREE COST HANDLE** — the cost of what the PPM emitter actually sees.
`shProgCtrlFree = (elimCtrlG shSlots shAnc shProgC).getD .skip` (`CtrlDescend.lean:64`) and
`shGadgetsCtl` is its twin-closed gadget environment (`:96`).  Fuel 40, as in the bridge probe.

Its `t` column IS the emitted π/8 site count up to the IQFT's synthesised rotations; its `rot`
column is the IQFT ladder alone. -/
def shCEfree : CostExpr :=
  (Circ.costSym (Circ.pevalAt shGadgetsCtl [] [] 40 shProgCtrlFree)).getD (CostExpr.lit {})

/-- ★ the control-free handle is not a default either. -/
theorem shCEfree_isSome :
    (Circ.costSym (Circ.pevalAt shGadgetsCtl [] [] 40 shProgCtrlFree)).isSome = true := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEfree_isSome

/-! # §1b  THE PARAMETER POINT

`Shor.prog`'s `params` line is `m, bits, N, a, ainv, rec` (`ProgramRow.lean:93` builds the
`VarEnv` in that order).  `N a ainv` occur in the cost expression ONLY inside `GPred`s
(`iteE`/`testBit`/`isZero`): they select branches, they never scale counts.  `rec` is not read by
the cost at all — that is `shCE_readsVar_rec`, and it is why the QUBIT summand downstream must read
`rec` from the program header rather than from any cost column. -/

/-- A parameter point of `Shor.prog`.

⚠⚠ **THE `rec` FIELD IS SPELLED `recWidth`.**  A structure field named `rec` collides with the
auto-generated recursor `ShorPt.rec` and Lean refuses the declaration outright
(`(kernel) constant has already been declared 'ShorPt.rec'`), so the field carries the name of what
it means — the width of the `.prog`'s record/workspace band, the `rec` of `params m, bits, N, a,
ainv, rec`.  `ShorPt.env` puts it back under the artifact's own key `"rec"`, so the `VarEnv` the
cost is evaluated at is unaffected. -/
structure ShorPt where
  m : Nat
  bits : Nat
  N : Nat
  a : Nat
  ainv : Nat
  recWidth : Nat
deriving Repr, DecidableEq

/-- the point's `VarEnv`, in the artifact's own order (`ProgramRow.lean:93`). -/
def ShorPt.env (p : ShorPt) : VarEnv := shorEnv p.m p.bits p.N p.a p.ainv p.recWidth

/-- ★ **[CTRL-2]** the cost of the parsed program does not read `rec`. -/
theorem shCE_readsVar_rec : shCE.readsVar "rec" = false := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_readsVar_rec

/-- ★ the same for the control-free handle. -/
theorem shCEfree_readsVar_rec : shCEfree.readsVar "rec" = false := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEfree_readsVar_rec

/-- **LEGALITY IS THE PARSED `requires`.**  This conjunction is, conjunct for conjunct and in
order, the conclusion of `shCons_decode` (`RequiresDecode.lean:118-122`) — the ℕ facts that file
DERIVES from `shShorReq.requires`, which is itself pinned to the artifact by
`shor_requires_split : shShorReq.requires = SProp'.imp shAnt shCons := rfl`.

`dim` is the ambient SEMANTIC dimension (the `requires` says `rec + m + m ≤ dim`), a separate
argument — it is not a qubit count. -/
def ShorPt.legalAt (dim : Nat) (p : ShorPt) : Prop :=
  0 < p.m ∧ 1 ≤ p.bits ∧ 2 * p.N ≤ 2 ^ p.bits ∧ (p.a * p.ainv) % p.N = 1
    ∧ p.m + 4 * p.bits + 3 ≤ p.recWidth ∧ p.recWidth + p.m + p.m ≤ dim ∧ p.a % p.N ≠ 1

/-- ★ **[CTRL-3] THE TIE TO THE PARSE.**  `legalAt` cannot drift from the `.prog` text without
this theorem breaking: it is `shCons_decode` and nothing else, so the ℕ conjunction above is the
artifact's own consequent rather than a restatement of it (the
`a-requires-conjunct-restated-in-nat-is-not-the-parsed-one` hazard).

The hypotheses are exactly `shCons_decode`'s: a grounding of the seven program parameters in the
spec `Ctx`, `0 < N` (needed because `SProp'.holds` compares at ℂ and `%` at `N = 0` is not the ℕ
one), and the binder value `z` for the block's own `∀ r < N`. -/
theorem legalAt_of_holds (de : DefEnv) (F : Nat) (c : Ctx) (p : ShorPt) (dim : Nat)
    (G : ShorGrounding de F c p.m p.bits p.N p.a p.ainv p.recWidth dim) (hN0 : 0 < p.N) (z : ℂ)
    (h : SProp'.holds de F (c.withVar "r" z) shCons) : p.legalAt dim :=
  shCons_decode de F c p.m p.bits p.N p.a p.ainv p.recWidth dim G hN0 z h

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.legalAt_of_holds

/-- **THE WITNESS POINT** — the smallest setting the artifact's own `requires` admits, and the
point every `rfl`/`decide` pin in this lane is taken at.  It is the same point
`Shor.qppm`'s `witness` line declares, so Lean and the OCaml compiler ground in one place.
`2·3 ≤ 2³`, `(2·2) % 3 = 1`, `4 + 4·3 + 3 = 19`. -/
def witnessPt : ShorPt := ⟨4, 3, 3, 2, 2, 19⟩

/-- ★ the witness point is LEGAL — the anti-vacuity inhabitant of `legalAt`, without which every
`∀ p, p.legalAt dim → …` headline downstream could be empty. -/
theorem witnessPt_legal : witnessPt.legalAt 27 := by
  unfold ShorPt.legalAt witnessPt
  decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.witnessPt_legal

/-! # §1c  THE WITNESS-POINT COST, and the same numbers about `Circ.cost?` -/

/-- ★★★ **THE COST OF THE PARSED PROGRAM AT THE WITNESS POINT.**  Every number below is produced by
the kernel from `Shor.prog` itself. -/
theorem shCE_witness :
    shCE.eval witnessPt.env []
      = { t := 35370, toff := 5052, cliff := 10494, rot := 20742, meas := 4 } := by rfl

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_witness

/-- the T column at the witness. -/
theorem shCE_t_witness : (shCE.eval witnessPt.env []).t = 35370 := by rw [shCE_witness]


#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_t_witness
/-- the TOFFOLI column at the witness. -/
theorem shCE_toff_witness : (shCE.eval witnessPt.env []).toff = 5052 := by rw [shCE_witness]


#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_toff_witness
/-- the CLIFFORD column at the witness. -/
theorem shCE_cliff_witness : (shCE.eval witnessPt.env []).cliff = 10494 := by rw [shCE_witness]


#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_cliff_witness
/-- the ROTATION column at the witness — a PHANTOM of the ABC decomposition, see
`rot_is_phantom_witness`. -/
theorem shCE_rot_witness : (shCE.eval witnessPt.env []).rot = 20742 := by rw [shCE_witness]


#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_rot_witness
/-- the MEASUREMENT column at the witness: the program's four terminal measurements. -/
theorem shCE_meas_witness : (shCE.eval witnessPt.env []).meas = 4 := by rw [shCE_witness]


#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_meas_witness
/-- an `Option` whose `isSome` is known IS its `getD`, spelled once. -/
private theorem option_eq_some_getD {α : Type _} {o : Option α} (d : α) (h : o.isSome = true) :
    o = some (o.getD d) := by
  cases o with
  | none => exact absurd h (by simp)
  | some _ => rfl

/-- `shCE` IS the symbolic cost of the parsed, partially evaluated program — not a default. -/
theorem shCE_costSym_eq :
    Circ.costSym (Circ.pevalAt shGadgets [] [] 24 shProgC) = some shCE :=
  option_eq_some_getD (CostExpr.lit {}) shCE_isSome

/-- ★★★ **THE SAME NUMBERS, ABOUT `Circ.cost?` OF THE PARSED PROGRAM.**  Routed through
`costSym_sound` (`Shor/Program/CostSym.lean:290`), so the claim is about the repo's CONCRETE cost
walk over the partially evaluated parse, not only about the symbolic expression `shCE`.  This is
the pin that makes `shCE` unable to be a second, independently drifting cost model. -/
theorem shCE_cost?_witness :
    (Circ.pevalAt shGadgets [] [] 24 shProgC).cost? witnessPt.env []
      = some { t := 35370, toff := 5052, cliff := 10494, rot := 20742, meas := 4 } := by
  rw [costSym_sound [] witnessPt.env _ shCE shCE_costSym_eq, shCE_witness]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_cost?_witness

/-! # §1d  THE CONTROLS -/

/-- ★★★ **[CTRL-5] THE ROTATION COLUMN OF THE CONTROL-FULL HANDLE IS A PHANTOM.**

One theorem, three conjuncts, so the two lowerings can never be silently swapped:
* the control-FREE handle — what the PPM emitter sees — has `rot = 6` at the witness;
* the control-FULL handle has `rot = 20742`, a 3457× inflation produced entirely by the ABC
  decomposition's 36 rotations per controlled Toffoli, which the emitter never emits;
* and the 6 IS the IQFT ladder's own closed form `(m − 1)(m − 2)` at `m = 4` — the `k ≥ 2`
  diagonal of `crzCost`, the only rotations `Shor.prog` actually contains.

⚠ The design note wrote the ladder as `3·m·(m−1)/2`, which is 18 at `m = 4`, not 6; the ladder
count is `(m−1)(m−2)`, and the third conjunct here is stated in the form the kernel confirms. -/
theorem rot_is_phantom_witness :
    (shCEfree.eval witnessPt.env []).rot = 6
      ∧ (shCE.eval witnessPt.env []).rot = 20742
      ∧ (witnessPt.m - 1) * (witnessPt.m - 2) = 6 :=
  ⟨by decide, shCE_rot_witness, by decide⟩

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.rot_is_phantom_witness

/-- ★★ **[CTRL-8] FUEL IS NOT A KNOB.**  An under-fuelled `Circ.pevalAt` leaves calls unresolved
and prices a truncated program plausibly (memory `under-fuelled-elabat-prices-a-plausible-wrong-
number`, `one-fuel-short-frees-the-loop-variable`).  At 23, 24 and 25 the symbolic walk succeeds. -/
theorem shCE_fuel_stable :
    ∀ f ∈ [23, 24, 25],
      (Circ.costSym (Circ.pevalAt shGadgets [] [] f shProgC)).isSome = true := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_fuel_stable

/-- ★★ and one fuel BELOW the handle's own gives the very same partially evaluated circuit — so 24
is past the fixed point, not at its edge.  (`Circ.pevalAt` stops as soon as `hasCall` is false, so
equality here says the program was fully resolved already at 23.) -/
theorem shCE_fuel23_eq :
    Circ.pevalAt shGadgets [] [] 23 shProgC = Circ.pevalAt shGadgets [] [] 24 shProgC := by rfl

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_fuel23_eq

/-! ### COMPUTED, NOT VERIFIED

The two lines below are `#guard`s: they are compiled-code computations, not kernel-checked
theorems, and are recorded only because the control-free cost vector's remaining four columns are
consumed downstream (`Model.lean`'s `magicDemand`/`magicFloor`) before §2 pins them. -/

#guard shCEfree.eval (shorEnv 4 3 3 2 2 19) []
        == { t := 23274, toff := 3324, cliff := 142, rot := 6, meas := 4 }
#guard (shCE.eval (shorEnv 4 3 3 2 2 19) []).t > (shCEfree.eval (shorEnv 4 3 3 2 2 19) []).t

-- §2 (W2-T11) — the control-free witness pins and the `floorR_t_le_emitted` control are APPENDED
-- here by task W2-T11.  Do not renumber §1; W2-T11 owns everything below this marker.

end FormalRV.Audit.Vanilla.SystemBounds
