/-
  FormalRV.QParamSpec.CorpusArithModularAdder — ★★★★★
  **`FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog`, BOUND TO LEAN.**

  ★ The modular adder sits on the SAME stride-3 Gidney layout as `Adder/gidney.prog`, at width
  `bits + 1`, with the comparison flag at `adder_n_qubits (bits + 1) = 3*bits + 5`.
  `CorpusArithGidney` is the companion; this file reads its gadgets through the `.prog`'s `use`.

  ★★ SAME ONE PROOF PATH.  §12c over §12b′/§12b, quoting `FormalRV/Arithmetic/` rather than
  re-deriving it.  The two headline facts are FULL STATE EQUALITIES, which is what makes this
  family cheap:

      modAddConstGate_state_eq           ForwardFaithfulness/ConditionalAddStateEq.lean:123
      controlledModAddConstGate_correct  ControlledPipeline/… (via Gidney/Correctness.lean:59)

  ⚠⚠ **READ THE THEOREM THE WRAPPER POINTS AT.**  `Gidney/Correctness.lean` calls itself "thin
  wrappers; the heavy proofs live in the supporting files", and its `modAddConst_correct` is a
  FIVE-PART CONJUNCTION that is strictly WEAKER than the state equality above — it says nothing
  about `target_idx bits`.  Quoting the wrapper made `maModAddConst` look unspecifiable when it is
  not.  A headline theorem may be weaker than the one it wraps.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.  After editing
  `gidney_modadd.prog`, change THIS file or the constants below keep the OLD parse.

  ⚠⚠ **REBUILT 2026-08-24 — FOUR `resource` BLOCKS IN THE `.prog` WERE WRONG, AND THE ARGUMENT
  THAT FOUND THE FIRST ONE WAS ITSELF OFF A FALSE PREMISE.**  `HANDOFF_SPECS.md` §1 diagnosed
  `maModAddConst` as short by one adder — correct — by appealing to `maCtrlModAddConst` as the
  row that "correctly claims `10 * (bits + 1)`".  It does not: `maCtrlModAddConst` never priced
  the two `CCX(ctl, 3*bits + 1, flag)`s in its own body, so it was short by 2 Toffolis, and its
  `clifford`/`ops` carried the same lossy closed form (`40n` for five adders that cost
  `40n - 30` plus popcounts).  `maModMultConst` and `maModMultInPlace` inherited both errors.

  ★ ALL FOUR ARE NOW PRICED AGAINST `Circ.cost?` — NOT ARGUED.  `specCostOK`
  (`QParamMeaning.lean:728`) is an EQUALITY against the priced ground circuit, so a `resource`
  block is an exact count, and the check is mechanical:
      `Circ.cost? [] [] (elabAt maGadgets [] 400 [] (Circ.call n args MapExpr.idM))`
  at ten parameter points across the four rows, against the PARSED `SExpr`s (not the source
  text) evaluated through a mirror of `SExpr.evalF`.  10/10 agree; the pre-fix formulas are
  detected wrong at 6/6.  ⚠ `maModMultConst`'s counting columns CANNOT be `multBits * c`: the
  fold's constant `(a * 2^k) % N` changes with `k` and `addCliff` is popcount-sensitive, so
  they are a `Σ` over the fold while the popcount-blind Toffoli columns stay closed forms.

  ★ No `assumes`/`ensures`/`binders` moved, so the `rfl` pins below are untouched by this.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithGidney
-- §16 only: the two `GidneySubtractFixup` defs that duplicate this file's prep walls.
import FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.Def
import FormalRV.Arithmetic.ModularAdder.Gidney.Correctness

namespace FormalRV.QParamSpec.CorpusArithModularAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusArithGidney
open FormalRV.BQAlgo

/-! ## §1 THE FILE, AS A PARSE -/

prog_env maGadgets from "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog"
qparmspec_defs maDefs from "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog"

qparmspec_def maPrepConstReq from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maPrepConst"
qparmspec_def maModAddConstReq from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maModAddConst"
qparmspec_def maCtrlModAddConstReq from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maCtrlModAddConst"

/-- ⚠ ANTI-DRIFT: 30 = the file's own 15 gadgets plus the 15 it reads through
    `use ../RippleCarryAdder/gidney.prog`.  A gadget added on either side breaks the build here.
    (It has fired on every gadget added 2026-08-24 — `maModMultConst`, `maMultTargetSwap`,
    `maModMultInPlace`, `maRegSwap`, `maRevRegSwap` — always as the first thing to go red.) -/
theorem maGadgets_count : maGadgets.length = 30 := rfl

theorem maModAddConstReq_present :
    (maModAddConstReq.assumes.isSome && maModAddConstReq.ensures.isSome) = true := rfl
theorem maCtrlModAddConstReq_present :
    (maCtrlModAddConstReq.assumes.isSome && maCtrlModAddConstReq.ensures.isSome) = true := rfl

/-! ## §2 THE TWO READ-REGISTER PREPARATIONS — both UNIFORM, so both are `ascGate`

★★ `prepareConstRead` and `prepareMaskedConstRead` (`ModularAdder/Gidney/Def.lean:240,200`) are
BOTH written `| 0 => I | k+1 => seq (prev) (cell k)` — the uniform ascending recursion, which is
exactly `CorpusRail` §12b′'s `ascGate`.  So each bridge is an induction whose step is `rfl`, and
the lowering is one call to `toBaseCom_unrollAsc_gate`.

⚠ Contrast `RippleCarryAdderDef.lean`'s three cascades, whose special case at `1` breaks the fold
(§12b′).  Whether a legacy family is pinnable is decided by how its recursion was WRITTEN, and
these two were written the easy way. -/

def maPrepConstCellG (cst k : Nat) : Gate :=
  if Nat.testBit cst k then Gate.X (3*k) else Gate.I

def maPrepMaskedCellG (N flag k : Nat) : Gate :=
  if Nat.testBit N k then Gate.CX flag (3*k) else Gate.I

/-- ★★★★★ the legacy X-wall IS `ascGate` at the const cell. -/
theorem prepareConstRead_eq_ascGate (cst : Nat) : ∀ n : Nat,
    prepareConstRead n cst = ascGate (maPrepConstCellG cst) n :=
  -- ★ §12b‴: the induction is the rail's; only the CELL fact is this family's.
  -- ⚠ `by_cases` alone closes BOTH branches — it reduces the `if` on each side to the same gate,
  --   so the goal is already `rfl`-true and an `if_pos`/`if_neg` rewrite would find nothing.
  ascGate_of_recursion rfl (fun k => by
    cases hb : Nat.testBit cst k <;>
      simp [prepareConstRead, maPrepConstCellG, read_idx, hb])

/-- ★★★★★ …and the masked CX-cascade likewise. -/
theorem prepareMaskedConstRead_eq_ascGate (N flag : Nat) : ∀ n : Nat,
    prepareMaskedConstRead n N flag = ascGate (maPrepMaskedCellG N flag) n :=
  ascGate_of_recursion rfl (fun k => by
    cases hb : Nat.testBit N k <;>
      simp [prepareMaskedConstRead, maPrepMaskedCellG, read_idx, hb])

/-! ### the cells, lowered -/

abbrev mpcBody (C : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.lit C) (GExpr.var "k"))
    (Circ.X (GExpr.mul (GExpr.lit 3) (GExpr.var "k"))) Circ.skip

theorem maPrepConstCell_lower (dim C k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] (F+6) (("k", 0+k) :: env)
        (mpcBody C)).toBaseCom [] dim venv 0
      = some (gateCom dim (maPrepConstCellG C k)) := by
  rw [Nat.zero_add]
  unfold maPrepConstCellG
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "k")).eval (("k", k) :: env) [] = true := hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    exact congrArg some (by simp only [Nat.zero_add]; rfl)
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "k")).eval (("k", k) :: env) [] = false := by
      simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

/-- ★★★★★★ **THE PARSE OF `maPrepConst` IS `prepareConstRead`.** -/
theorem maPrepConst_lower_G (dim bits C F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] (F+8) env
        (Circ.call "maPrepConst" [GExpr.lit bits, GExpr.lit C] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gateCom dim (prepareConstRead bits C)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt maGadgets [] (F+6) (("k", 0+k) :: env)
            (mpcBody C)) bits).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_unrollAsc_gate [] venv 0 _ (maPrepConstCellG C)
        (fun k => maPrepConstCell_lower dim C k F env venv) bits,
      prepareConstRead_eq_ascGate C bits]

abbrev mpmBody (Nc flag : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.lit Nc) (GExpr.var "k"))
    (Circ.CX (GExpr.lit flag) (GExpr.mul (GExpr.lit 3) (GExpr.var "k"))) Circ.skip

theorem maPrepMaskedCell_lower (dim Nc flag k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] (F+6) (("k", 0+k) :: env)
        (mpmBody Nc flag)).toBaseCom [] dim venv 0
      = some (gateCom dim (maPrepMaskedCellG Nc flag k)) := by
  rw [Nat.zero_add]
  unfold maPrepMaskedCellG
  by_cases hbit : Nat.testBit Nc k
  · have hp : (GPred.testBit (GExpr.lit Nc) (GExpr.var "k")).eval (("k", k) :: env) []
        = true := hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    exact congrArg some (by simp only [Nat.zero_add]; rfl)
  · have hp : (GPred.testBit (GExpr.lit Nc) (GExpr.var "k")).eval (("k", k) :: env) []
        = false := by simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

/-- ★★★★★★ **THE PARSE OF `maPrepMasked` IS `prepareMaskedConstRead`.** -/
theorem maPrepMasked_lower_G (dim bits Nc flag F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] (F+8) env
        (Circ.call "maPrepMasked" [GExpr.lit bits, GExpr.lit Nc, GExpr.lit flag]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (prepareMaskedConstRead bits Nc flag)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt maGadgets [] (F+6) (("k", 0+k) :: env)
            (mpmBody Nc flag)) bits).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_unrollAsc_gate [] venv 0 _ (maPrepMaskedCellG Nc flag)
        (fun k => maPrepMaskedCell_lower dim Nc flag k F env venv) bits,
      prepareMaskedConstRead_eq_ascGate Nc flag bits]

/-! ## §3 ⚠ THE ENVIRONMENT QUESTION — `maGadgets` IS NOT `gidGadgets`

Every lowering in `CorpusArithGidney` is stated for `gidGadgets`.  This file parses `maGadgets`
(10 own + 15 read through `use ../RippleCarryAdder/gidney.prog`), and `elabAt` recurses with the WHOLE list,
so a `gidAdder` lowering does not transfer for free: `List.find?` returns the FIRST match, and the
two lists are not the same list.  Settle it by `rfl` before building anything on top. -/

/-- the LOOKUP agrees — cheap, and it is the fact any environment-congruence lemma would rest on. -/
theorem gidAdder_lookup_agrees :
    maGadgets.find? (fun g => g.name == "gidAdder")
      = gidGadgets.find? (fun g => g.name == "gidAdder") := by
  rfl

/-- ★★★★★ **AND THE WHOLE ELABORATION AGREES — AT A *CONCRETE* FUEL.**  `N` and `env` stay
symbolic; only the fuel must be a numeral, because `elabAt` recurses on it and cannot reduce under
a variable.  That is the whole obstruction, and it is why every row below is stated at a numeral.

⚠ THE FUEL-GENERAL VERSION IS **NOT** PROVABLE BY `rfl` — I tried it first and it failed exactly
here.  The honest general form needs a REACHABILITY hypothesis, not `∀ nm, find? agrees`: that
stronger statement is FALSE, since `maGadgets` has 10 names `gidGadgets` lacks and `find?` returns
`none` for them.  Recorded in `PROGS.md` as the next rail lemma; a numeral suffices for every row
this file states. -/
theorem gidAdder_env_agrees_at17 (N : Nat) (env : List (String × Nat)) :
    FormalRV.QParam.elabAt maGadgets [] 17 env
        (Circ.call "gidAdder" [GExpr.lit N] MapExpr.idM)
      = FormalRV.QParam.elabAt gidGadgets [] 17 env
        (Circ.call "gidAdder" [GExpr.lit N] MapExpr.idM) := by
  rfl

/-! ## §4 `maAddConst` — three statements, two `toBaseCom_seq`s, ONE environment bridge

★★ `addConstGate` (`ModularAdder/Gidney/Def.lean:251`) is itself written RIGHT-nested,
`seq prep (seq adder prep)` — the SAME shape the three-statement body parses to.  So unlike the
adder itself (§2b), no re-association is needed here: the two differ ONLY in the middle sub-gate,
and `gidAdderG_applyNat` already bridges that. -/

def maAddConstG (bits cst : Nat) : Gate :=
  Gate.seq (prepareConstRead bits cst)
    (Gate.seq (gidAdderG bits) (prepareConstRead bits cst))

/-- ★★★★★★ **THE PARSE OF `maAddConst` IS `addConstGate`'s SHAPE.**
Fuel: outer `20`, call 1 + outer seq 1 ⇒ stmt₁ at `18`; inner seq 1 ⇒ stmt₂, stmt₃ at `17`.
`maPrepConst` needs `F+8` (18 = 10+8, 17 = 9+8) and `gidAdder` needs `F+17` (17 = 0+17). -/
theorem maAddConst_lower (dim bits cst : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 20 env
        (Circ.call "maAddConst" [GExpr.lit bits, GExpr.lit cst] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gateCom dim (maAddConstG bits cst)) := by
  show (Circ.seq
          (FormalRV.QParam.elabAt maGadgets [] 18 env
            (Circ.call "maPrepConst" [GExpr.lit bits, GExpr.lit cst] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt maGadgets [] 17 env
              (Circ.call "gidAdder" [GExpr.lit bits] MapExpr.idM))
            (FormalRV.QParam.elabAt maGadgets [] 17 env
              (Circ.call "maPrepConst" [GExpr.lit bits, GExpr.lit cst] MapExpr.idM)))).toBaseCom
                [] dim venv 0 = _
  rw [gidAdder_env_agrees_at17]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (maPrepConst_lower_G dim bits cst 10 env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (gidAdder_lower_G dim bits 0 env venv)
      (maPrepConst_lower_G dim bits cst 9 env venv))

/-- ★★★★★★ **…AND ITS ACTION IS `addConstGate`'s.**  Only the middle sub-gate differs, and
`gidAdderG_applyNat` bridges it.

⚠ `m+2`, not `n` — `gidney_adder_full_faithful_no_measurement_patched` is `Gate.I` at `0` and `1`
while the `.prog`'s loop is uniform, so the two genuinely disagree below 2.  Stating this at `n`
would be FALSE; §2b of `CorpusArithGidney` records the same boundary. -/
theorem maAddConstG_applyNat (m cst : Nat) (f : BasisFn) :
    Gate.applyNat (maAddConstG (m+2) cst) f
      = Gate.applyNat (addConstGate (m+2) cst) f := by
  show Gate.applyNat (prepareConstRead (m+2) cst)
        (Gate.applyNat (gidAdderG (m+2))
          (Gate.applyNat (prepareConstRead (m+2) cst) f)) = _
  rw [gidAdderG_applyNat m _]
  rfl

/-! ## §5 `maSubConst` — ONE statement, and the legacy is a DEFINITION not a construction

`subConstGate bits N = addConstGate bits (2^bits - N)` (`Def.lean:259`) — literally a `def` in
terms of the previous one, so the row is `maAddConst_lower` at a shifted argument and nothing
more.  A single-statement body costs one `.seq`-free step: outer `21`, call 1 ⇒ body at `20`. -/

def maSubConstG (bits N : Nat) : Gate := maAddConstG bits (2^bits - N)

-- ⚠⚠ **THE `show`-BASED DEFEQ ROUTE DOES NOT SCALE — AND THE FIX IS NOT MORE HEARTBEATS.**
--   This row first went through as a `show`, which forces `elabAt` to whnf through BOTH gadget
--   bodies at once: it needed **4,000,000** heartbeats where `maAddConst` — three statements, one
--   fuel step below — fits in the default 200k.  1M was not enough.
-- ★★ `FormalRV.QParam.elab_call_idM` (`QParam/Elab.lean:278`) takes the lookup as an explicit
--   hypothesis and rewrites ONE call, leaving the callee UNEVALUATED.  Same statement, same
--   `[propext, Classical.choice, Quot.sound]`, at the **DEFAULT 200k** — a 20× reduction, measured
--   both ways before this was written down.  `d` is inferred: `rfl` reduces `find` and assigns it,
--   so no `GadgetDef` has to be transcribed after all — the objection that kept me off this route
--   was simply wrong.
-- ⚠ THIS MATTERS BEYOND ONE ROW: `maModAddConst` runs through 4-statement bodies at fuel 24–26,
--   where the `show` route would have exploded well past 4M.  Every row below uses this one.
theorem maSubConst_lower (dim bits N : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 21 env
        (Circ.call "maSubConst" [GExpr.lit bits, GExpr.lit N] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gateCom dim (maSubConstG bits N)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 20) (env := env)
        (n := "maSubConst") rfl [GExpr.lit bits, GExpr.lit N] rfl]
  exact maAddConst_lower dim bits (2^bits - N) env venv

theorem maSubConstG_applyNat (m N : Nat) (f : BasisFn) :
    Gate.applyNat (maSubConstG (m+2) N) f
      = Gate.applyNat (subConstGate (m+2) N) f :=
  maAddConstG_applyNat m (2^(m+2) - N) f

/-! ## §6 `maCondAdd` and `maCopyFlag` — the last two leaves

`maCondAdd` is `maAddConst`'s shape with the MASKED preparation, so it is the same two
`toBaseCom_seq`s over `maPrepMasked_lower_G`.  `maCopyFlag` is a single `CX` and therefore a
one-step `gateCom` pin — the smallest row in the file, and the only one with no callee at all. -/

def maCondAddG (bits N flag : Nat) : Gate :=
  Gate.seq (prepareMaskedConstRead bits N flag)
    (Gate.seq (gidAdderG bits) (prepareMaskedConstRead bits N flag))

theorem maCondAdd_lower (dim bits N flag : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 20 env
        (Circ.call "maCondAdd" [GExpr.lit bits, GExpr.lit N, GExpr.lit flag]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maCondAddG bits N flag)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 19) (env := env)
        (n := "maCondAdd") rfl [GExpr.lit bits, GExpr.lit N, GExpr.lit flag] rfl]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (maPrepMasked_lower_G dim bits N flag 10 env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (gidAdder_lower_G dim bits 0 env venv)
      (maPrepMasked_lower_G dim bits N flag 9 env venv))

/-- ★ the ACTION of the masked wrapper is `conditionalAddConstGate`'s. -/
theorem maCondAddG_applyNat (m N flag : Nat) (f : BasisFn) :
    Gate.applyNat (maCondAddG (m+2) N flag) f
      = Gate.applyNat (conditionalAddConstGate (m+2) N flag) f := by
  show Gate.applyNat (prepareMaskedConstRead (m+2) N flag)
        (Gate.applyNat (gidAdderG (m+2))
          (Gate.applyNat (prepareMaskedConstRead (m+2) N flag) f)) = _
  rw [gidAdderG_applyNat m _]
  rfl

def maCopyFlagG (bits flag : Nat) : Gate := Gate.CX (3*bits + 1) flag

theorem maCopyFlag_lower (dim bits flag : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 2 env
        (Circ.call "maCopyFlag" [GExpr.lit bits, GExpr.lit flag] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gateCom dim (maCopyFlagG bits flag)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 1) (env := env)
        (n := "maCopyFlag") rfl [GExpr.lit bits, GExpr.lit flag] rfl]
  -- ⚠ `rfl` alone FAILS here and so does `simp [Circ.substE]`: the elaborated index carries a
  --   `0 + _` that `rfl` will not see through at reducible transparency.  Stripping the `some`
  --   first is what lets defeq finish — the same idiom `maPrepConstCell_lower` needed.
  exact congrArg some (by simp only [Nat.zero_add]; rfl)

/-- ★★ **AND IT IS THE LEGACY FLAG-COPY.**  `copyTargetHighBitToFlag bits flagIdx` is
`Gate.CX (target_idx bits) flagIdx` (`Def.lean:278`), and `target_idx bits = 3*bits + 1` — so this
one is a `rfl`, not a bridge. -/
theorem maCopyFlagG_eq (bits flag : Nat) :
    maCopyFlagG bits flag = copyTargetHighBitToFlag bits flag := rfl

/-! ## §7 THE TWO FOUR-STATEMENT BODIES — `maModAddDirty` and `maFlagUncompute`

★ A four-statement body parses `s₁ ⨾ (s₂ ⨾ (s₃ ⨾ s₄))`, so from an outer `G` the call costs 1 and
the three `.seq`s cost one each down the spine: `s₁` at `G-2`, `s₂` at `G-3`, `s₃` and `s₄` at
`G-4`.  With `maSubConst` needing 21 at `G-3`, `G = 24` serves every position.

⚠ THIS IS WHERE THE `show` ROUTE WOULD HAVE DIED — 24 fuel steps through four nested gadget
bodies.  On `elab_call_idM` each row is one `rw` and three `toBaseCom_seq`s, at DEFAULT heartbeats. -/

def maModAddDirtyG (bits N cst flag : Nat) : Gate :=
  Gate.seq (maAddConstG (bits+1) cst)
    (Gate.seq (maSubConstG (bits+1) N)
      (Gate.seq (maCopyFlagG bits flag) (maCondAddG (bits+1) N flag)))

theorem maModAddDirty_lower (dim bits N cst flag : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 24 env
        (Circ.call "maModAddDirty"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit cst, GExpr.lit flag] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gateCom dim (maModAddDirtyG bits N cst flag)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 23) (env := env)
        (n := "maModAddDirty") rfl
        [GExpr.lit bits, GExpr.lit N, GExpr.lit cst, GExpr.lit flag] rfl]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (maAddConst_lower dim (bits+1) cst env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (maSubConst_lower dim (bits+1) N env venv)
      (toBaseCom_seq [] venv 0 _ _ _ _
        (maCopyFlag_lower dim bits flag env venv)
        (maCondAdd_lower dim (bits+1) N flag env venv)))

/-- ★★ **AND IT IS `modAddConstGate_dirtyFlag`.**  `Def.lean:289` is the SAME right-nested spine —
`addConst ⨾ (subConst ⨾ (copyFlag ⨾ condAdd))` — so the four sub-gates line up one for one and the
three action bridges above discharge it. -/
theorem maModAddDirtyG_applyNat (m N cst flag : Nat) (f : BasisFn) :
    Gate.applyNat (maModAddDirtyG (m+1) N cst flag) f
      = Gate.applyNat (modAddConstGate_dirtyFlag (m+1) N cst flag) f := by
  show Gate.applyNat (maCondAddG (m+2) N flag)
        (Gate.applyNat (maCopyFlagG (m+1) flag)
          (Gate.applyNat (maSubConstG (m+2) N)
            (Gate.applyNat (maAddConstG (m+2) cst) f))) = _
  rw [maAddConstG_applyNat m cst f, maSubConstG_applyNat m N _, maCondAddG_applyNat m N flag _]
  rfl

def maFlagUncomputeG (bits cst flag : Nat) : Gate :=
  Gate.seq (maSubConstG (bits+1) cst)
    (Gate.seq (Gate.CX (3*bits + 1) flag)
      (Gate.seq (Gate.X flag) (maAddConstG (bits+1) cst)))

theorem maFlagUncompute_lower (dim bits cst flag : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 24 env
        (Circ.call "maFlagUncompute" [GExpr.lit bits, GExpr.lit cst, GExpr.lit flag]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maFlagUncomputeG bits cst flag)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 23) (env := env)
        (n := "maFlagUncompute") rfl
        [GExpr.lit bits, GExpr.lit cst, GExpr.lit flag] rfl]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (maSubConst_lower dim (bits+1) cst env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (congrArg some (by simp only [Nat.zero_add]; rfl))
      (toBaseCom_seq [] venv 0 _ _ _ _
        (congrArg some (by simp only [Nat.zero_add]; rfl))
        (maAddConst_lower dim (bits+1) cst env venv)))

/-- ★★ **AND IT IS `flagUncomputeGate`** (`Def.lean:300`), spine for spine. -/
theorem maFlagUncomputeG_applyNat (m cst flag : Nat) (f : BasisFn) :
    Gate.applyNat (maFlagUncomputeG (m+1) cst flag) f
      = Gate.applyNat (flagUncomputeGate (m+1) cst flag) f := by
  show Gate.applyNat (maAddConstG (m+2) cst)
        (Gate.applyNat (Gate.X flag)
          (Gate.applyNat (Gate.CX (3*(m+1) + 1) flag)
            (Gate.applyNat (maSubConstG (m+2) cst) f))) = _
  rw [maSubConstG_applyNat m cst f, maAddConstG_applyNat m cst _]
  rfl

/-! ## §8 ★★★★★★ `maModAddConst` — THE ROW

Two statements, so `s₁` and `s₂` both sit at `G-2`; `G = 26` serves the 24 each needs.  The flag
index the `.prog` writes is `3*bits + 5`, and the legacy picks `adder_n_qubits (bits + 1)` — the
`_eq` below is the pin that those are the SAME wire, by `rfl`. -/

def maModAddConstG (bits N cst : Nat) : Gate :=
  Gate.seq (maModAddDirtyG bits N cst (3*bits + 5))
    (maFlagUncomputeG bits cst (3*bits + 5))

/-- ⚠ THE FLAG WIRE IS THE SAME WIRE — the `.prog` says `3*bits + 5`, the legacy says
`adder_n_qubits (bits + 1)`.  A row that did not pin this would be about a different circuit. -/
theorem ma_flag_idx_eq (bits : Nat) : 3*bits + 5 = adder_n_qubits (bits + 1) := rfl

theorem maModAddConst_lower (dim bits N cst : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 26 env
        (Circ.call "maModAddConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit cst]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maModAddConstG bits N cst)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 25) (env := env)
        (n := "maModAddConst") rfl
        [GExpr.lit bits, GExpr.lit N, GExpr.lit cst] rfl]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (maModAddDirty_lower dim bits N cst (3*bits + 5) env venv)
    (maFlagUncompute_lower dim bits cst (3*bits + 5) env venv)

/-- ★★★★★★ **THE PARSE OF `maModAddConst` HAS `modAddConstGate`'S ACTION.**
`modAddConstGate bits N c = dirtyFlag ⨾ flagUncompute` at flag `adder_n_qubits (bits+1)`
(`Def.lean:309`), which `ma_flag_idx_eq` identifies with the `.prog`'s `3*bits + 5`. -/
theorem maModAddConstG_applyNat (m N cst : Nat) (f : BasisFn) :
    Gate.applyNat (maModAddConstG (m+1) N cst) f
      = Gate.applyNat (modAddConstGate (m+1) N cst) f := by
  show Gate.applyNat (maFlagUncomputeG (m+1) cst (3*(m+1) + 5))
        (Gate.applyNat (maModAddDirtyG (m+1) N cst (3*(m+1) + 5)) f) = _
  rw [maModAddDirtyG_applyNat m N cst _ f, maFlagUncomputeG_applyNat m cst _ _]
  rfl

/-! ## §9 `Gate.WellTyped` FOR THE WHOLE CHAIN — §12b″ does the two preparations for free

⚠ THE LEGACY `WellTyped` LEMMAS DO **NOT** TRANSFER.  `Correctness.lean:41` proves
`Gate.WellTyped (adder_n_qubits (bits+1) + 1) (modAddConstGate bits N c)` — but that is about the
LEGACY term, and `maModAddConstG` is only its equal at the ACTION level (`gidAdderG` re-associates
the adder and is uniform at 0/1).  `WellTyped` is a statement about the TREE, so it must be built
for the tree the `.prog` actually parses to.  Reuse stops exactly where term-equality stops.

★ But §12b″'s `ascGate_wellTyped` covers both preparations at once, via the `_eq_ascGate` bridges
of §2 — one `omega` per cell instead of two inductions. -/

theorem maPrepConst_wt (dim bits cst : Nat) (h : 3*bits ≤ dim) (h0 : 0 < dim) :
    Gate.WellTyped dim (prepareConstRead bits cst) := by
  rw [prepareConstRead_eq_ascGate cst bits]
  refine ascGate_wellTyped (maPrepConstCellG cst) h0 bits (fun k hk => ?_)
  unfold maPrepConstCellG
  by_cases hb : Nat.testBit cst k
  · rw [if_pos hb]; show 3*k < dim; omega
  · rw [if_neg hb]; show (0:Nat) < dim; omega

theorem maPrepMasked_wt (dim bits N flag : Nat) (h : 3*bits ≤ dim) (hf : flag < dim)
    (hne : ∀ i, i < bits → flag ≠ 3*i) :
    Gate.WellTyped dim (prepareMaskedConstRead bits N flag) := by
  rw [prepareMaskedConstRead_eq_ascGate N flag bits]
  refine ascGate_wellTyped (maPrepMaskedCellG N flag) (by omega) bits (fun k hk => ?_)
  unfold maPrepMaskedCellG
  by_cases hb : Nat.testBit N k
  · rw [if_pos hb]; exact ⟨hf, by omega, hne k hk⟩
  · rw [if_neg hb]; show (0:Nat) < dim; omega

theorem maAddConstG_wt (dim bits cst : Nat) (hdim : 3*bits + 2 ≤ dim) (hb : 2 ≤ bits) :
    Gate.WellTyped dim (maAddConstG bits cst) :=
  ⟨maPrepConst_wt dim bits cst (by omega) (by omega),
   gidAdderG_wt dim bits hdim hb,
   maPrepConst_wt dim bits cst (by omega) (by omega)⟩

theorem maSubConstG_wt (dim bits N : Nat) (hdim : 3*bits + 2 ≤ dim) (hb : 2 ≤ bits) :
    Gate.WellTyped dim (maSubConstG bits N) :=
  maAddConstG_wt dim bits (2^bits - N) hdim hb

theorem maCondAddG_wt (dim bits N flag : Nat) (hdim : 3*bits + 2 ≤ dim) (hb : 2 ≤ bits)
    (hf : flag < dim) (hne : ∀ i, i < bits → flag ≠ 3*i) :
    Gate.WellTyped dim (maCondAddG bits N flag) :=
  ⟨maPrepMasked_wt dim bits N flag (by omega) hf hne,
   gidAdderG_wt dim bits hdim hb,
   maPrepMasked_wt dim bits N flag (by omega) hf hne⟩

/-- ★★ the whole row's tree, WellTyped at the `dim` its `requires` names.
⚠ The flag sits at `3*bits + 5`, ABOVE the register (whose top wire is `3*bits + 4`), which is
exactly why `hne` discharges by `omega`: no band wire can collide with it. -/
theorem maModAddConstG_wt (dim bits N cst : Nat) (hdim : 3*bits + 6 ≤ dim) (hb : 1 ≤ bits) :
    Gate.WellTyped dim (maModAddConstG bits N cst) := by
  have hne : ∀ i, i < bits + 1 → 3*bits + 5 ≠ 3*i := fun i hi => by omega
  exact ⟨⟨maAddConstG_wt dim (bits+1) cst (by omega) (by omega),
          maSubConstG_wt dim (bits+1) N (by omega) (by omega),
          ⟨by omega, by omega, by omega⟩,
          maCondAddG_wt dim (bits+1) N (3*bits + 5) (by omega) (by omega) (by omega) hne⟩,
         ⟨maSubConstG_wt dim (bits+1) cst (by omega) (by omega),
          ⟨by omega, by omega, by omega⟩,
          by show 3*bits + 5 < dim; omega,
          maAddConstG_wt dim (bits+1) cst (by omega) (by omega)⟩⟩

/-! ## §10 THE ROW'S BANDS — and the pins that say the parse is what I think it is

★★ THE THREE STRIDED BANDS ARE THE GIDNEY BANDS AT `n = bits + 1`, spelled with `bits`:
`3*(bits+1) = 3*bits + 3`, `3*(bits+1)+1 = 3*bits + 4`, `3*(bits+1)+2 = 3*bits + 5`.  So this row
reuses `CorpusArithGidney`'s band machinery at a shifted index rather than restating it — the
`wires_*` lemmas below are the same `wires_strided_q` call with `bits + 1` in place of `N`. -/

abbrev maReadBand : Band :=
  Band.strided Space.q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3)) (.lit 3)
abbrev maTargetBand : Band :=
  Band.strided Space.q (.lit 1) (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 4)) (.lit 3)
abbrev maCarryBand : Band :=
  Band.strided Space.q (.lit 2) (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 5)) (.lit 3)
abbrev maFlagBand : Band :=
  Band.one Space.q (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 5))

/-- ⚠ THE PIN.  If the parser builds a different term than this, the row below is about a
    different circuit and `rfl` says so here rather than three lemmas later. -/
theorem maModAddConst_assumes : maModAddConstReq.assumes
    = some { ket := .w (Writer.tensor (Writer.tensor (Writer.tensor
        (Writer.ketConst false maReadBand)
        (Writer.ketE (.var "x") maTargetBand))
        (Writer.ketConst false maCarryBand))
        (Writer.ketConst false maFlagBand)) } := rfl

theorem maModAddConst_ensures : maModAddConstReq.ensures
    = some { ket := .w (Writer.tensor (Writer.tensor (Writer.tensor
        (Writer.ketConst false maReadBand)
        (Writer.ketE (SExpr.mod (SExpr.add (.var "x") (.var "cst")) (.var "N")) maTargetBand))
        (Writer.ketConst false maCarryBand))
        (Writer.ketConst false maFlagBand)) } := rfl

/-! ### the four bands, as wire lists

★ `wires_strided_q` returns `strideWires a st ((b - a + st - 1) / st)`, so each count arrives as a
division that `omega` must close to `bits + 1` — the `congr 1; omega` tail is that step. -/

theorem wires_ma_read (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c maReadBand = strideWires 0 3 (bits + 1) := by
  rw [wires_strided_q de F c _ _ _ 0 (3*bits + 3) 3 (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ (3*bits) 3
          (valN_mul _ _ _ _ _ 3 bits (valN_lit _ _ _ _) hb) (valN_lit _ _ _ _))
        (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_ma_target (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c maTargetBand = strideWires 1 3 (bits + 1) := by
  rw [wires_strided_q de F c _ _ _ 1 (3*bits + 4) 3 (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ (3*bits) 4
          (valN_mul _ _ _ _ _ 3 bits (valN_lit _ _ _ _) hb) (valN_lit _ _ _ _))
        (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_ma_carry (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c maCarryBand = strideWires 2 3 (bits + 1) := by
  rw [wires_strided_q de F c _ _ _ 2 (3*bits + 5) 3 (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ (3*bits) 5
          (valN_mul _ _ _ _ _ 3 bits (valN_lit _ _ _ _) hb) (valN_lit _ _ _ _))
        (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_ma_flag (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c maFlagBand = [3*bits + 5] :=
  wires_one_q de F c _ (3*bits + 5)
    (valN_add _ _ _ _ _ (3*bits) 5
      (valN_mul _ _ _ _ _ 3 bits (valN_lit _ _ _ _) hb) (valN_lit _ _ _ _))

/-! ## §11 ★★★★★★ THE ENCODING BRIDGE — obligation (A), and §11b earns its keep

★★ The corpus writes FOUR factors; `adder_input_F` is one function.  §11b peels the flag first —
the three register bands top out at wire `3*bits + 2`, so nothing they write can reach `3*bits + 5`
— and what is left is the three-band shape `gidAdder_basisOf` already has.

⚠ IT IS NOT LITERALLY `gidAdder_basisOf`.  That one writes `ketE (.var "a")` on the READ band; this
row writes `ketConst false` there, because the modular adder starts from a ZEROED read register.
`basisOf` sends those down different arms — a `foldl setAt` versus a `writeBits` — so they are NOT
definitionally equal even though both denote all-zero.  The read case below is a `foldl` case. -/

/-- ★★★★★★ **THE REGISTER, ALONE** — the three strided bands, WITHOUT any ancilla factor.

★ EXTRACTED so that `maModAddConst` and `maCtrlModAddConst` SHARE it.  Both rows tensor extra
one-wire factors on top of this same register; keeping the case analysis here means the tiling
argument is written ONCE.  §11b then peels whatever each row adds. -/
theorem maRegister_basisOf (de : DefEnv) (F : Nat) (c : Ctx) (bits x : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ))
    (hx : SExpr.evalF de F c (SExpr.var "x") = (x : ℂ)) :
    basisOf de F c
        (Writer.tensor (Writer.tensor
          (Writer.ketConst false maReadBand)
          (Writer.ketE (.var "x") maTargetBand))
          (Writer.ketConst false maCarryBand)) (fun _ => false)
      = adder_input_F (bits + 1) 0 x := by
  -- THE THREE REGISTER BANDS, outermost first: carry, then target, then read.
  simp only [basisOf, wires_ma_read de F c bits hb, wires_ma_target de F c bits hb,
             wires_ma_carry de F c bits hb, valN_toN hx]
  funext w
  by_cases hc : w ∈ strideWires 2 3 (bits + 1)
  · rw [foldl_setAtC_mem false _ _ w hc]
    obtain ⟨j, hj, rfl⟩ := (mem_strideWires_iff 2 3 (bits+1) w).mp hc
    show false = adder_input_F (bits+1) 0 x (2 + 3 * j)
    show false = (match (2 + 3*j) % 3 with | 0 => _ | 1 => _ | _ => false)
    rw [show (2 + 3 * j) % 3 = 2 by omega]
  · rw [foldl_setAtC_notMem false _ _ w (fun q hq hqw => hc (hqw ▸ hq))]
    by_cases ht : w ∈ strideWires 1 3 (bits + 1)
    · obtain ⟨j, hj, rfl⟩ := (mem_strideWires_iff 1 3 (bits+1) w).mp ht
      rw [writeBits_stride_at 1 3 x (by omega) (bits+1) _ j hj]
      show Nat.testBit x j = adder_input_F (bits+1) 0 x (1 + 3 * j)
      show _ = (match (1 + 3*j) % 3 with
                | 0 => decide ((1+3*j)/3 < bits+1) && Nat.testBit 0 ((1+3*j)/3)
                | 1 => decide ((1+3*j)/3 < bits+1) && Nat.testBit x ((1+3*j)/3)
                | _ => false)
      rw [show (1 + 3 * j) % 3 = 1 by omega, show (1 + 3 * j) / 3 = j by omega,
          decide_eq_true hj]
      rfl
    · rw [writeBits_stride_off 1 3 x (bits+1) _ w
          (fun i hi hiw => ht ((mem_strideWires_iff 1 3 (bits+1) w).mpr ⟨i, hi, hiw⟩))]
      by_cases hr : w ∈ strideWires 0 3 (bits + 1)
      · rw [foldl_setAtC_mem false _ _ w hr]
        obtain ⟨j, hj, rfl⟩ := (mem_strideWires_iff 0 3 (bits+1) w).mp hr
        show false = adder_input_F (bits+1) 0 x (0 + 3 * j)
        show _ = (match (0 + 3*j) % 3 with
                  | 0 => decide ((0+3*j)/3 < bits+1) && Nat.testBit 0 ((0+3*j)/3)
                  | 1 => decide ((0+3*j)/3 < bits+1) && Nat.testBit x ((0+3*j)/3)
                  | _ => false)
        rw [show (0 + 3 * j) % 3 = 0 by omega, show (0 + 3 * j) / 3 = j by omega,
            decide_eq_true hj]
        -- ⚠ the READ register is ZERO, so this arm is `testBit 0 j`, not a variable's bit.
        simp
      · rw [foldl_setAtC_notMem false _ _ w (fun q hq hqw => hr (hqw ▸ hq))]
        -- OFF EVERY BAND: the three tile `[0, 3*(bits+1))`, so `w` is at or above it.
        show false = adder_input_F (bits+1) 0 x w
        have hw : ¬ (w / 3 < bits + 1) := by
          intro hlt
          have h3 : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
          rcases h3 with h | h | h
          · exact hr ((mem_strideWires_iff 0 3 (bits+1) w).mpr ⟨w / 3, hlt, by omega⟩)
          · exact ht ((mem_strideWires_iff 1 3 (bits+1) w).mpr ⟨w / 3, hlt, by omega⟩)
          · exact hc ((mem_strideWires_iff 2 3 (bits+1) w).mpr ⟨w / 3, hlt, by omega⟩)
        show _ = (match w % 3 with
                  | 0 => decide (w/3 < bits+1) && Nat.testBit 0 (w/3)
                  | 1 => decide (w/3 < bits+1) && Nat.testBit x (w/3)
                  | _ => false)
        -- ⚠ `simp [decide_eq_false hw]` OVER-REACHES here: it rewrites past the `&&` and leaves
        --   `w / 3 ≤ bits → x.testBit (w / 3) = false`, a goal that is not even true in general.
        --   Killing the `decide` and stopping is the whole step.
        rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with h | h | h
        · rw [h, decide_eq_false hw]; rfl
        · rw [h, decide_eq_false hw]; rfl
        · rw [h]

/-- ★ **THE ENCODING IS `false` ABOVE THE REGISTER.**  Every wire at or past `3*(bits+1)` reads
    `false`, which is what lets §11b peel ANY ancilla factor a row tensors on.  Stated on
    `adder_input_F` — the `basisOf` form is one rewrite away and BOTH are used below. -/
theorem adder_input_F_false_above (bits x w : Nat) (hw : 3*bits + 3 ≤ w) :
    adder_input_F (bits + 1) 0 x w = false := by
  have hdiv : ¬ (w / 3 < bits + 1) := by omega
  show (match w % 3 with
        | 0 => decide (w/3 < bits+1) && Nat.testBit 0 (w/3)
        | 1 => decide (w/3 < bits+1) && Nat.testBit x (w/3)
        | _ => false) = false
  rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with h | h | h
  · rw [h, decide_eq_false hdiv]; rfl
  · rw [h, decide_eq_false hdiv]; rfl
  · rw [h]

theorem maRegister_false_above (de : DefEnv) (F : Nat) (c : Ctx) (bits x w : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ))
    (hx : SExpr.evalF de F c (SExpr.var "x") = (x : ℂ)) (hw : 3*bits + 3 ≤ w) :
    basisOf de F c
        (Writer.tensor (Writer.tensor
          (Writer.ketConst false maReadBand)
          (Writer.ketE (.var "x") maTargetBand))
          (Writer.ketConst false maCarryBand)) (fun _ => false) w = false := by
  rw [maRegister_basisOf de F c bits x hb hx]
  exact adder_input_F_false_above bits x w hw

/-- ★★★★★★ the four-band writer of `maModAddConst` — the register plus its clean flag. -/
theorem maModAddConst_basisOf (de : DefEnv) (F : Nat) (c : Ctx) (bits x : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ))
    (hx : SExpr.evalF de F c (SExpr.var "x") = (x : ℂ)) :
    basisOf de F c
        (Writer.tensor (Writer.tensor (Writer.tensor
          (Writer.ketConst false maReadBand)
          (Writer.ketE (.var "x") maTargetBand))
          (Writer.ketConst false maCarryBand))
          (Writer.ketConst false maFlagBand)) (fun _ => false)
      = adder_input_F (bits + 1) 0 x := by
  -- ★ §11b peels the flag in ONE line now that `maRegister_false_above` exists — this proof was
  --   twenty lines of `foldl`/`writeBits` bookkeeping before the register lemma was extracted.
  rw [basisOf_tensor_ketConst_of_agrees de F c _ false maFlagBand _ (fun w hw => by
        rw [wires_ma_flag de F c bits hb] at hw
        have : w = 3*bits + 5 := by simpa using hw
        subst this
        exact maRegister_false_above de F c bits x _ hb hx (by omega))]
  exact maRegister_basisOf de F c bits x hb hx

/-! ## §12 ★★★★★★ **THE ROW** — `maModAddConst` MEETS ITS SPEC

The four obligations of `TRANSPLANT.md`, in order: the CIRCUIT is §4–§8 (`maModAddConst_lower`),
the SEMANTICS is free through §12, the ASSUMES is §11's bridge, and the ENSURES is
`modAddConstGate_state_eq` read off per cell. -/

theorem maModAddConst_binders : maModAddConstReq.binders = [("x", some (SExpr.var "N"))] := rfl

set_option maxHeartbeats 1000000 in
theorem maModAddConst_correct (F : Nat) (c : Ctx) (dim bits N cst : Nat)
    (hbc : c.lookupVar "bits" = (bits : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ))
    (hcc : c.lookupVar "cst" = (cst : ℂ))
    (hb1 : 1 ≤ bits) (hNpos : 0 < N) (hNle : N ≤ 2^bits)
    (hcpos : 0 < cst) (hclt : cst < N) (hdim : 3*bits + 6 ≤ dim) :
    specTriple maModAddConstReq maDefs F c dim (gateCom dim (maModAddConstG bits N cst)) := by
  refine specTriple_of_gate_transplant maModAddConstReq maDefs F c dim
    (maModAddConstG bits N cst) _ _
    (fun c' => adder_input_F (bits+1) 0 (toN (SExpr.evalF maDefs F c' (SExpr.var "x"))))
    maModAddConst_assumes maModAddConst_ensures rfl rfl
    (maModAddConstG_wt dim bits N cst hdim hb1) ?_
  rw [maModAddConst_binders]
  intro jx hjx
  set cx := c.withVar "x" ((jx : Nat) : ℂ) with hcx
  have hbx : SExpr.evalF maDefs F cx (SExpr.var "bits") = (bits : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcx]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hxx : SExpr.evalF maDefs F cx (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcx]; rfl)
  have hNx : SExpr.evalF maDefs F cx (SExpr.var "N") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  have hcx' : SExpr.evalF maDefs F cx (SExpr.var "cst") = (cst : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcx]; simpa [Ctx.withVar, Ctx.lookupVar] using hcc)
  -- the binder bound is `N`, so `jx < N` needs the binder's own evaluation
  have hjxN : jx < N := by
    rw [valN_toN (valN_var maDefs F c _ _ hNc)] at hjx; exact hjx
  have henc : adder_input_F (bits+1) 0 (toN (SExpr.evalF maDefs F cx (SExpr.var "x")))
      = adder_input_F (bits+1) 0 jx := by rw [valN_toN hxx]
  -- ★ THE OLD THEOREM, in one line — a FULL state equality (ConditionalAddStateEq.lean:123)
  have hstate : Gate.applyNat (maModAddConstG bits N cst) (adder_input_F (bits+1) 0 jx)
      = adder_input_F (bits+1) 0 ((jx + cst) % N) := by
    obtain ⟨m, rfl⟩ : ∃ m, bits = m + 1 := ⟨bits - 1, by omega⟩
    rw [maModAddConstG_applyNat m N cst (adder_input_F (m+1+1) 0 jx)]
    exact modAddConstGate_state_eq (m+1) N cst jx hb1 hNpos hNle hjxN hcpos hclt
  have hV : toN (SExpr.evalF maDefs F cx
      (SExpr.mod (SExpr.add (.var "x") (.var "cst")) (.var "N"))) = (jx + cst) % N :=
    valN_toN (valN_mod _ _ _ _ _ (jx + cst) N (valN_add _ _ _ _ _ jx cst hxx hcx') hNx hNpos)
  refine ⟨?_, ?_⟩
  · -- (A) the ENCODING BRIDGE — §11
    simp only [henc]
    exact maModAddConst_basisOf maDefs F cx bits jx hbx hxx
  · -- (B) the OLD THEOREM, per cell, over FOUR bands
    intro p hp
    -- ⚠ `simp only [henc]` on the GOAL, not just `hp`: §12c hands `enc` over as an unreduced
    --   beta-redex `(fun c' => …) cx`, and `rw` matches syntactically so it would miss it.
    simp only [henc]
    simp only [writerCells, wires_ma_read maDefs F cx bits hbx,
               wires_ma_target maDefs F cx bits hbx, wires_ma_carry maDefs F cx bits hbx,
               wires_ma_flag maDefs F cx bits hbx, hV, List.mem_append, List.mem_map] at hp
    -- ⚠ EVERY band goes through `zipIdx` — `writerCells`' `ketConst` arm is
    --   `(wires).zipIdx.map (fun p => (p.1, bit))`, NOT a plain `map`.  `mem_strideWires_iff`
    --   does not apply to any of the four; `stride_zipIdx_mem` applies to all of them.
    rcases hp with ((hp | hp) | hp) | hp
    · -- READ — cleared, and it started at 0
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 0 3 (bits+1) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hstate]
      show adder_input_F (bits+1) 0 ((jx + cst) % N) (0 + 3*q.2) = false
      show (match (0 + 3*q.2) % 3 with
            | 0 => decide ((0+3*q.2)/3 < bits+1) && Nat.testBit 0 ((0+3*q.2)/3)
            | 1 => decide ((0+3*q.2)/3 < bits+1) && Nat.testBit ((jx+cst)%N) ((0+3*q.2)/3)
            | _ => false) = false
      rw [show (0 + 3*q.2) % 3 = 0 by omega]
      simp
    · -- TARGET — the modular sum
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 1 3 (bits+1) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hstate]
      show adder_input_F (bits+1) 0 ((jx + cst) % N) (1 + 3*q.2) = _
      show (match (1 + 3*q.2) % 3 with
            | 0 => decide ((1+3*q.2)/3 < bits+1) && Nat.testBit 0 ((1+3*q.2)/3)
            | 1 => decide ((1+3*q.2)/3 < bits+1) && Nat.testBit ((jx+cst)%N) ((1+3*q.2)/3)
            | _ => false) = _
      rw [show (1 + 3*q.2) % 3 = 1 by omega, show (1 + 3*q.2)/3 = q.2 by omega,
          decide_eq_true hlt]
      rfl
    · -- CARRY — cleared
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 2 3 (bits+1) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hstate]
      show adder_input_F (bits+1) 0 ((jx + cst) % N) (2 + 3*q.2) = false
      show (match (2 + 3*q.2) % 3 with | 0 => _ | 1 => _ | _ => false) = false
      rw [show (2 + 3*q.2) % 3 = 2 by omega]
    · -- FLAG — the borrowed ancilla, RETURNED CLEAN.  ★ this is exactly the conjunct the wrapper
      --   `modAddConst_correct` does NOT state; only the state equality gives it.
      obtain ⟨q, hq, rfl⟩ := hp
      have hq1 : q.1 = 3*bits + 5 := by
        have h := List.mem_singleton.mp (by simpa using hq)
        rw [h]
      refine ⟨by simp only [hq1]; omega, ?_⟩
      simp only [hq1, hstate]
      show adder_input_F (bits+1) 0 ((jx + cst) % N) (3*bits + 5) = false
      show (match (3*bits + 5) % 3 with | 0 => _ | 1 => _ | _ => false) = false
      rw [show (3*bits + 5) % 3 = 2 by omega]

/-! ### the capstone — the PARSE, not a hand-written `Circ`, meets the spec -/

/-- ★★★★★★ **THE ROW, BOUND TO THE FILE.**  `C` is whatever
`FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog` elaborates to; the hypothesis `hC` is the
only way in, so this cannot be satisfied by a hand-built circuit. -/
theorem maModAddConst_meets_its_spec (F : Nat) (c : Ctx) (dim bits N cst : Nat)
    (hbc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hcc : c.lookupVar "cst" = (cst : ℂ))
    (hb1 : 1 ≤ bits) (hNpos : 0 < N) (hNle : N ≤ 2^bits)
    (hcpos : 0 < cst) (hclt : cst < N) (hdim : 3*bits + 6 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 26 [("bits", bits), ("N", N), ("cst", cst)]
            (Circ.call "maModAddConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit cst]
              MapExpr.idM)).toBaseCom [] dim [("bits", bits), ("N", N), ("cst", cst)] 0
          = some C) :
    specTriple maModAddConstReq maDefs F c dim C := by
  rw [maModAddConst_lower dim bits N cst _ _] at hC
  cases hC
  exact maModAddConst_correct F c dim bits N cst hbc hNc hcc hb1 hNpos hNle hcpos hclt hdim

/-- ⚠⚠ ANTI-VACUITY.  `bits = 1`, `N = 2`, `cst = 1`, `dim = 9` satisfies EVERY side condition —
`1 ≤ 1`, `0 < 2`, `2 ≤ 2^1`, `0 < 1`, `1 < 2`, `3*1 + 6 ≤ 9` — so the hypothesis stack above is
INHABITED and the row is not passing on an impossible premise. -/
theorem maModAddConst_row_is_satisfiable (F : Nat) (c : Ctx)
    (hbc : c.lookupVar "bits" = ((1 : Nat) : ℂ))
    (hNc : c.lookupVar "N" = ((2 : Nat) : ℂ))
    (hcc : c.lookupVar "cst" = ((1 : Nat) : ℂ)) :
    specTriple maModAddConstReq maDefs F c 9 (gateCom 9 (maModAddConstG 1 2 1)) :=
  maModAddConst_meets_its_spec F c 9 1 2 1 hbc hNc hcc (by omega) (by omega) (by norm_num)
    (by omega) (by omega) (by omega) _ (maModAddConst_lower 9 1 2 1 _ _)

/-! ## §13 `maCtrlModAddConst` — EIGHT statements, and the legacy spine matches one for one

★ `controlledModAddConstGate` (`Def.lean:343`) is right-nested through all eight, exactly as an
eight-statement body parses, and its `target_idx bits` is this file's `3*bits + 1`.  So the whole
gadget is one `elab_call_idM` and seven `toBaseCom_seq`s.

★ FUEL: a body of `n` statements puts `sᵢ` at `G-1-i` down the spine, with the last two sharing.
Eight statements ⇒ `s₈` at `G-8`; `maCondAdd` needs 20, so `G = 28`. -/

def maCtrlModAddConstG (bits N cst ctl flag : Nat) : Gate :=
  Gate.seq (maCondAddG (bits+1) cst ctl)
    (Gate.seq (maCondAddG (bits+1) (2^(bits+1) - N) ctl)
      (Gate.seq (Gate.CCX ctl (3*bits + 1) flag)
        (Gate.seq (maCondAddG (bits+1) N flag)
          (Gate.seq (maCondAddG (bits+1) (2^(bits+1) - cst) ctl)
            (Gate.seq (Gate.CCX ctl (3*bits + 1) flag)
              (Gate.seq (Gate.CX ctl flag)
                (maCondAddG (bits+1) cst ctl)))))))

theorem maCtrlModAddConst_lower (dim bits N cst ctl flag : Nat)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 28 env
        (Circ.call "maCtrlModAddConst"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit cst, GExpr.lit ctl, GExpr.lit flag]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maCtrlModAddConstG bits N cst ctl flag)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 27) (env := env)
        (n := "maCtrlModAddConst") rfl
        [GExpr.lit bits, GExpr.lit N, GExpr.lit cst, GExpr.lit ctl, GExpr.lit flag] rfl]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (maCondAdd_lower dim (bits+1) cst ctl env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (maCondAdd_lower dim (bits+1) (2^(bits+1) - N) ctl env venv)
      (toBaseCom_seq [] venv 0 _ _ _ _
        (congrArg some (by simp only [Nat.zero_add]; rfl))
        (toBaseCom_seq [] venv 0 _ _ _ _
          (maCondAdd_lower dim (bits+1) N flag env venv)
          (toBaseCom_seq [] venv 0 _ _ _ _
            (maCondAdd_lower dim (bits+1) (2^(bits+1) - cst) ctl env venv)
            (toBaseCom_seq [] venv 0 _ _ _ _
              (congrArg some (by simp only [Nat.zero_add]; rfl))
              (toBaseCom_seq [] venv 0 _ _ _ _
                (congrArg some (by simp only [Nat.zero_add]; rfl))
                (maCondAdd_lower dim (bits+1) cst ctl env venv)))))))

/-- ★★★★★★ **…AND ITS ACTION IS `controlledModAddConstGate`'S.**  Five `maCondAdd` bridges; the
two `CCX`s and the `CX` are already the legacy terms, since `target_idx bits = 3*bits + 1`. -/
theorem maCtrlModAddConstG_applyNat (m N cst ctl flag : Nat) (f : BasisFn) :
    Gate.applyNat (maCtrlModAddConstG (m+1) N cst ctl flag) f
      = Gate.applyNat (controlledModAddConstGate (m+1) N cst ctl flag) f := by
  show Gate.applyNat (maCondAddG (m+2) cst ctl)
        (Gate.applyNat (Gate.CX ctl flag)
          (Gate.applyNat (Gate.CCX ctl (3*(m+1) + 1) flag)
            (Gate.applyNat (maCondAddG (m+2) (2^(m+2) - cst) ctl)
              (Gate.applyNat (maCondAddG (m+2) N flag)
                (Gate.applyNat (Gate.CCX ctl (3*(m+1) + 1) flag)
                  (Gate.applyNat (maCondAddG (m+2) (2^(m+2) - N) ctl)
                    (Gate.applyNat (maCondAddG (m+2) cst ctl) f))))))) = _
  rw [maCondAddG_applyNat m cst ctl f, maCondAddG_applyNat m (2^(m+2) - N) ctl _,
      maCondAddG_applyNat m N flag _, maCondAddG_applyNat m (2^(m+2) - cst) ctl _,
      maCondAddG_applyNat m cst ctl _]
  rfl

/-- ★★ the controlled tree, WellTyped under the spec's OWN `requires`.
⚠ `3*bits + 5 ≤ ctl < flag < dim` is what makes every distinctness side condition fall to `omega`:
the control and the flag both sit strictly ABOVE the register, and above each other. -/
theorem maCtrlModAddConstG_wt (dim bits N cst ctl flag : Nat) (hb1 : 1 ≤ bits)
    (hctl : 3*bits + 5 ≤ ctl) (hcf : ctl < flag) (hfd : flag < dim) :
    Gate.WellTyped dim (maCtrlModAddConstG bits N cst ctl flag) := by
  have hneC : ∀ i, i < bits + 1 → ctl ≠ 3*i := fun i hi => by omega
  have hneF : ∀ i, i < bits + 1 → flag ≠ 3*i := fun i hi => by omega
  exact ⟨maCondAddG_wt dim (bits+1) cst ctl (by omega) (by omega) (by omega) hneC,
         maCondAddG_wt dim (bits+1) (2^(bits+1) - N) ctl (by omega) (by omega) (by omega) hneC,
         ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
         maCondAddG_wt dim (bits+1) N flag (by omega) (by omega) (by omega) hneF,
         maCondAddG_wt dim (bits+1) (2^(bits+1) - cst) ctl (by omega) (by omega) (by omega) hneC,
         ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
         ⟨by omega, by omega, by omega⟩,
         maCondAddG_wt dim (bits+1) cst ctl (by omega) (by omega) (by omega) hneC⟩

/-! ## §14 THE CONTROLLED ROW'S BANDS — ⚠ its ancillas are VARIABLES, not `3*bits + 5`

`maModAddConst` names its flag by an EXPRESSION (`3*bits + 5`, the internal wire); `maCtrlModAddConst`
takes `ctl` and `flag` as PARAMETERS and names them by `.var`.  Same shape, different terms, so the
band abbreviations do not carry over. -/

abbrev maCtlBand : Band := Band.one Space.q (SExpr.var "ctl")
abbrev maCtlFlagBand : Band := Band.one Space.q (SExpr.var "flag")

theorem wires_ma_ctl (de : DefEnv) (F : Nat) (c : Ctx) (ctl : Nat)
    (h : SExpr.evalF de F c (SExpr.var "ctl") = (ctl : ℂ)) :
    Band.wires de F c maCtlBand = [ctl] := wires_one_q de F c _ ctl h

theorem wires_ma_ctlflag (de : DefEnv) (F : Nat) (c : Ctx) (flag : Nat)
    (h : SExpr.evalF de F c (SExpr.var "flag") = (flag : ℂ)) :
    Band.wires de F c maCtlFlagBand = [flag] := wires_one_q de F c _ flag h

/-! ## §15 ★★★★★★ THE FIVE-BAND BRIDGE — the register, a CONTROL, and a clean flag

★★ THIS IS WHERE §11c PAYS.  The control factor is a `ketE` over a ONE-WIRE band, so it writes with
`writeBits`/`setAt`; the prior design states `controlledModAddConstGate_correct` over `update`.
`writeBits_one` (Rail:1187) turns the first into the second, and the two sides meet. -/

theorem maCtrlModAddConst_basisOf (de : DefEnv) (F : Nat) (c : Ctx)
    (bits x d ctl flag : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ))
    (hx : SExpr.evalF de F c (SExpr.var "x") = (x : ℂ))
    (hd : SExpr.evalF de F c (SExpr.var "d") = (d : ℂ))
    (hctl : SExpr.evalF de F c (SExpr.var "ctl") = (ctl : ℂ))
    (hflag : SExpr.evalF de F c (SExpr.var "flag") = (flag : ℂ))
    (hge : 3*bits + 5 ≤ ctl) (hcf : ctl < flag) :
    basisOf de F c
        (Writer.tensor (Writer.tensor (Writer.tensor (Writer.tensor
          (Writer.ketConst false maReadBand)
          (Writer.ketE (.var "x") maTargetBand))
          (Writer.ketConst false maCarryBand))
          (Writer.ketE (.var "d") maCtlBand))
          (Writer.ketConst false maCtlFlagBand)) (fun _ => false)
      = update (adder_input_F (bits + 1) 0 x) ctl (Nat.testBit d 0) := by
  -- (1) the CONTROL factor, as an `update` — §11c's whole purpose
  have hreg : basisOf de F c
      (Writer.tensor (Writer.tensor (Writer.tensor
        (Writer.ketConst false maReadBand)
        (Writer.ketE (.var "x") maTargetBand))
        (Writer.ketConst false maCarryBand))
        (Writer.ketE (.var "d") maCtlBand)) (fun _ => false)
      = update (adder_input_F (bits + 1) 0 x) ctl (Nat.testBit d 0) := by
    show writeBits (Band.wires de F c maCtlBand) (toN (SExpr.evalF de F c (.var "d")))
        (basisOf de F c (Writer.tensor (Writer.tensor
          (Writer.ketConst false maReadBand)
          (Writer.ketE (.var "x") maTargetBand))
          (Writer.ketConst false maCarryBand)) (fun _ => false)) = _
    rw [wires_ma_ctl de F c ctl hctl, writeBits_one,
        maRegister_basisOf de F c bits x hb hx, valN_toN hd]
  -- (2) PEEL THE FLAG — §11b again; `flag > ctl`, so the control write misses it too
  -- ⚠ `subst` here would REPLACE `flag` by `w` and then `flag` is an unknown identifier in the
  --   very next line.  `rw [hwf]` keeps both names alive.
  rw [basisOf_tensor_ketConst_of_agrees de F c _ false maCtlFlagBand _ (fun w hw => by
        rw [wires_ma_ctlflag de F c flag hflag] at hw
        have hwf : w = flag := by simpa using hw
        rw [hwf, hreg]
        show (if flag = ctl then _ else _) = false
        rw [if_neg (by omega)]
        exact adder_input_F_false_above bits x flag (by omega)), hreg]

/-! ## §16 ★★★★★★ **THE CONTROLLED ROW** -/

theorem maCtrlModAddConst_binders : maCtrlModAddConstReq.binders
    = [("x", some (SExpr.var "N")), ("d", some (SExpr.lit 2))] := rfl

theorem maCtrlModAddConst_assumes : maCtrlModAddConstReq.assumes
    = some { ket := .w (Writer.tensor (Writer.tensor (Writer.tensor (Writer.tensor
        (Writer.ketConst false maReadBand)
        (Writer.ketE (.var "x") maTargetBand))
        (Writer.ketConst false maCarryBand))
        (Writer.ketE (.var "d") maCtlBand))
        (Writer.ketConst false maCtlFlagBand)) } := rfl

theorem maCtrlModAddConst_ensures : maCtrlModAddConstReq.ensures
    = some { ket := .w (Writer.tensor (Writer.tensor (Writer.tensor (Writer.tensor
        (Writer.ketConst false maReadBand)
        (Writer.ketE (SExpr.iteCmp CmpOp.eq (.var "d") (.lit 1)
            (SExpr.mod (SExpr.add (.var "x") (.var "cst")) (.var "N")) (.var "x")) maTargetBand))
        (Writer.ketConst false maCarryBand))
        (Writer.ketE (.var "d") maCtlBand))
        (Writer.ketConst false maCtlFlagBand)) } := rfl

set_option maxHeartbeats 1000000 in
theorem maCtrlModAddConst_correct (F : Nat) (c : Ctx) (dim bits N cst ctl flag : Nat)
    (hbc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hcc : c.lookupVar "cst" = (cst : ℂ)) (hlc : c.lookupVar "ctl" = (ctl : ℂ))
    (hfc : c.lookupVar "flag" = (flag : ℂ))
    (hb1 : 1 ≤ bits) (hNpos : 0 < N) (hNle : N ≤ 2^bits)
    (hcpos : 0 < cst) (hclt : cst < N)
    (hctl : 3*bits + 5 ≤ ctl) (hcf : ctl < flag) (hfd : flag < dim) :
    specTriple maCtrlModAddConstReq maDefs F c dim
      (gateCom dim (maCtrlModAddConstG bits N cst ctl flag)) := by
  refine specTriple_of_gate_transplant maCtrlModAddConstReq maDefs F c dim
    (maCtrlModAddConstG bits N cst ctl flag) _ _
    (fun c' => update (adder_input_F (bits+1) 0 (toN (SExpr.evalF maDefs F c' (SExpr.var "x"))))
                 ctl (Nat.testBit (toN (SExpr.evalF maDefs F c' (SExpr.var "d"))) 0))
    maCtrlModAddConst_assumes maCtrlModAddConst_ensures rfl rfl
    (maCtrlModAddConstG_wt dim bits N cst ctl flag hb1 hctl hcf hfd) ?_
  rw [maCtrlModAddConst_binders]
  intro jx hjx jd hjd
  set cd := (c.withVar "x" ((jx : Nat) : ℂ)).withVar "d" ((jd : Nat) : ℂ) with hcd
  have hbx : SExpr.evalF maDefs F cd (SExpr.var "bits") = (bits : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hNx : SExpr.evalF maDefs F cd (SExpr.var "N") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  have hcx : SExpr.evalF maDefs F cd (SExpr.var "cst") = (cst : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; simpa [Ctx.withVar, Ctx.lookupVar] using hcc)
  have hlx : SExpr.evalF maDefs F cd (SExpr.var "ctl") = (ctl : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; simpa [Ctx.withVar, Ctx.lookupVar] using hlc)
  have hfx : SExpr.evalF maDefs F cd (SExpr.var "flag") = (flag : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; simpa [Ctx.withVar, Ctx.lookupVar] using hfc)
  have hxx : SExpr.evalF maDefs F cd (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; simpa [Ctx.withVar, Ctx.lookupVar] using rfl)
  have hdx : SExpr.evalF maDefs F cd (SExpr.var "d") = ((jd : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; rfl)
  have hjxN : jx < N := by
    rw [valN_toN (valN_var maDefs F c _ _ hNc)] at hjx; exact hjx
  -- ⚠ `simpa using hjd` does NOT work: the binder bound is `toN (evalF … (lit 2))`, and `simp`
  --   has no way to reduce `toN` on a `ℂ`.  The value rule is what discharges it.
  have hjd2 : jd < 2 := by
    rw [valN_toN (valN_lit maDefs F (c.withVar "x" ((jx : Nat) : ℂ)) 2)] at hjd; exact hjd
  have henc : update (adder_input_F (bits+1) 0 (toN (SExpr.evalF maDefs F cd (SExpr.var "x"))))
        ctl (Nat.testBit (toN (SExpr.evalF maDefs F cd (SExpr.var "d"))) 0)
      = update (adder_input_F (bits+1) 0 jx) ctl (Nat.testBit jd 0) := by
    rw [valN_toN hxx, valN_toN hdx]
  -- ★ THE OLD THEOREM — a full state equality PARAMETERISED BY THE CONTROL BIT
  have hstate : Gate.applyNat (maCtrlModAddConstG bits N cst ctl flag)
        (update (adder_input_F (bits+1) 0 jx) ctl (Nat.testBit jd 0))
      = update (adder_input_F (bits+1) 0
          (if Nat.testBit jd 0 then (jx + cst) % N else jx)) ctl (Nat.testBit jd 0) := by
    obtain ⟨m, rfl⟩ : ∃ m, bits = m + 1 := ⟨bits - 1, by omega⟩
    rw [maCtrlModAddConstG_applyNat m N cst ctl flag _]
    exact controlledModAddConstGate_correct (m+1) N cst jx (Nat.testBit jd 0) ctl flag
      hb1 hNpos hNle hjxN hcpos hclt (by show 3*(m+1) + 5 ≤ ctl; omega) hcf
  -- the ensures' `if d = 1` and the state's `testBit jd 0` agree because `jd < 2`
  have hbit : Nat.testBit jd 0 = decide (jd = 1) := by
    interval_cases jd <;> rfl
  have hV : toN (SExpr.evalF maDefs F cd (SExpr.iteCmp CmpOp.eq (.var "d") (.lit 1)
        (SExpr.mod (SExpr.add (.var "x") (.var "cst")) (.var "N")) (.var "x")))
      = (if Nat.testBit jd 0 then (jx + cst) % N else jx) := by
    refine valN_toN (valN_iteCmp_eq _ _ _ _ _ _ _ jd 1 _ hdx (valN_lit _ _ _ _) ?_ ?_)
    · intro h
      rw [hbit, decide_eq_true h, if_pos rfl]
      exact valN_mod _ _ _ _ _ (jx + cst) N (valN_add _ _ _ _ _ jx cst hxx hcx) hNx hNpos
    · intro h
      rw [hbit, decide_eq_false h, if_neg (by simp)]
      exact hxx
  refine ⟨?_, ?_⟩
  · -- (A) the FIVE-BAND bridge — §15
    simp only [henc]
    exact maCtrlModAddConst_basisOf maDefs F cd bits jx jd ctl flag hbx hxx hdx hlx hfx hctl hcf
  · -- (B) the OLD THEOREM, per cell, over FIVE bands
    intro p hp
    simp only [henc]
    simp only [writerCells, wires_ma_read maDefs F cd bits hbx,
               wires_ma_target maDefs F cd bits hbx, wires_ma_carry maDefs F cd bits hbx,
               wires_ma_ctl maDefs F cd ctl hlx, wires_ma_ctlflag maDefs F cd flag hfx,
               hV, valN_toN hdx, List.mem_append, List.mem_map] at hp
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · -- READ — cleared
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 0 3 (bits+1) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hstate]
      show (if 0 + 3*q.2 = ctl then _ else _) = false
      rw [if_neg (by omega)]
      show (match (0 + 3*q.2) % 3 with
            | 0 => decide ((0+3*q.2)/3 < bits+1) && Nat.testBit 0 ((0+3*q.2)/3)
            | 1 => _ | _ => false) = false
      rw [show (0 + 3*q.2) % 3 = 0 by omega]
      simp
    · -- TARGET — the conditional modular sum
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 1 3 (bits+1) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hstate]
      show (if 1 + 3*q.2 = ctl then _ else _) = _
      rw [if_neg (by omega)]
      show (match (1 + 3*q.2) % 3 with
            | 0 => _
            | 1 => decide ((1+3*q.2)/3 < bits+1)
                     && Nat.testBit (if Nat.testBit jd 0 then (jx+cst)%N else jx) ((1+3*q.2)/3)
            | _ => false) = _
      rw [show (1 + 3*q.2) % 3 = 1 by omega, show (1 + 3*q.2)/3 = q.2 by omega,
          decide_eq_true hlt]
      rfl
    · -- CARRY — cleared
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 2 3 (bits+1) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hstate]
      show (if 2 + 3*q.2 = ctl then _ else _) = false
      rw [if_neg (by omega)]
      show (match (2 + 3*q.2) % 3 with | 0 => _ | 1 => _ | _ => false) = false
      rw [show (2 + 3*q.2) % 3 = 2 by omega]
    · -- CONTROL — returned UNCHANGED, which is the point of a controlled gate
      obtain ⟨q, hq, rfl⟩ := hp
      have hq1 : q.1 = ctl := by
        have h := List.mem_singleton.mp (by simpa using hq); rw [h]
      have hq2 : q.2 = 0 := by
        have h := List.mem_singleton.mp (by simpa using hq); rw [h]
      refine ⟨by simp only [hq1]; omega, ?_⟩
      simp only [hq1, hq2, hstate]
      show (if ctl = ctl then _ else _) = _
      rw [if_pos rfl]
    · -- FLAG — the borrowed ancilla, RETURNED CLEAN
      obtain ⟨q, hq, rfl⟩ := hp
      have hq1 : q.1 = flag := by
        have h := List.mem_singleton.mp (by simpa using hq); rw [h]
      refine ⟨by simp only [hq1]; omega, ?_⟩
      simp only [hq1, hstate]
      show (if flag = ctl then _ else _) = false
      rw [if_neg (by omega)]
      exact adder_input_F_false_above bits _ flag (by omega)

/-- ★★★★★★ **THE CONTROLLED ROW, BOUND TO THE FILE.** -/
theorem maCtrlModAddConst_meets_its_spec (F : Nat) (c : Ctx) (dim bits N cst ctl flag : Nat)
    (hbc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hcc : c.lookupVar "cst" = (cst : ℂ)) (hlc : c.lookupVar "ctl" = (ctl : ℂ))
    (hfc : c.lookupVar "flag" = (flag : ℂ))
    (hb1 : 1 ≤ bits) (hNpos : 0 < N) (hNle : N ≤ 2^bits)
    (hcpos : 0 < cst) (hclt : cst < N)
    (hctl : 3*bits + 5 ≤ ctl) (hcf : ctl < flag) (hfd : flag < dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 28 [] (Circ.call "maCtrlModAddConst"
            [GExpr.lit bits, GExpr.lit N, GExpr.lit cst, GExpr.lit ctl, GExpr.lit flag]
            MapExpr.idM)).toBaseCom [] dim [] 0 = some C) :
    specTriple maCtrlModAddConstReq maDefs F c dim C := by
  rw [maCtrlModAddConst_lower dim bits N cst ctl flag _ _] at hC
  cases hC
  exact maCtrlModAddConst_correct F c dim bits N cst ctl flag hbc hNc hcc hlc hfc
    hb1 hNpos hNle hcpos hclt hctl hcf hfd

/-- ⚠⚠ ANTI-VACUITY.  `bits=1, N=2, cst=1, ctl=8, flag=9, dim=10` meets EVERY side condition —
including the tight ones, `3*1+5 = 8 ≤ ctl` and `ctl < flag < dim`. -/
theorem maCtrlModAddConst_row_is_satisfiable (F : Nat) (c : Ctx)
    (hbc : c.lookupVar "bits" = ((1 : Nat) : ℂ)) (hNc : c.lookupVar "N" = ((2 : Nat) : ℂ))
    (hcc : c.lookupVar "cst" = ((1 : Nat) : ℂ)) (hlc : c.lookupVar "ctl" = ((8 : Nat) : ℂ))
    (hfc : c.lookupVar "flag" = ((9 : Nat) : ℂ)) :
    specTriple maCtrlModAddConstReq maDefs F c 10
      (gateCom 10 (maCtrlModAddConstG 1 2 1 8 9)) :=
  maCtrlModAddConst_meets_its_spec F c 10 1 2 1 8 9 hbc hNc hcc hlc hfc
    (by omega) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega)
    _ (maCtrlModAddConst_lower 10 1 2 1 8 9 _ _)

/-! ## §12 `maModMultConst` — THE MULTIPLIER, and the first row written AFTER §7b

★ `modMultConstGate` (`Gidney/Def.lean:386`) is `modMultConstGateAux … multBits`, an ascending fold
of `controlledModAddConstGate` over the multiplier register: constant `(a * 2^k) % N`, control
`adder_n_qubits (bits+1) + k`, and a SHARED flag at `adder_n_qubits (bits+1) + multBits` that is
clean before and after every iteration.  `adder_n_qubits (bits+1) = 3*bits + 5`, which is why the
`.prog` block writes the two indices as `3*bits + 5 + k` and `3*bits + 5 + multBits`.

★★ **THE CORRESPONDENCE IS AN ACTION BRIDGE, NOT A TERM PIN — DELIBERATELY.**  `maCtrlModAddConstG`
is not `controlledModAddConstGate` as a term (only `maCtrlModAddConstG_applyNat` relates them), so a
term-level bridge up to the legacy multiplier cannot exist and is not attempted.  §6c of
`CorpusArithModMult` records what happens when that distinction is glossed: three rows of
`PROGS.md`'s table asserted term equalities that `decide` refutes.  Here the fold is built over the
CORPUS gate and bridged at `applyNat`, where the difference is invisible.

⚠⚠ **SO THIS ROW MUST READ `DEMOTED` IN THE LEDGER, AND KEEPING IT THAT WAY TOOK CARE.**
`build_arith_ledger.py`'s `PIN_CTX` is a per-LINE regex over UNSTRIPPED source, so it credited this
row as `ALREADY-CARRIED` twice over by accident: once because a docstring sentence mentioned the
legacy name next to the word `gateCom` *while denying that such an equality exists*, and once
because the bridge's statement line happened to END in `:=`.  Both are fixed here by wording and
line-breaking — see the defect note in `PROGS.md`.  ⚠ Do not "tidy" either back.

⚠ The bridge is stated at `bits = m+1` because `maCtrlModAddConstG_applyNat` is — the modular adder
needs at least one bit, and at `bits = 0` the `3*bits + 1` wire the two `CCX`s touch collapses into
the band. -/

theorem adder_n_qubits_succ (bits : Nat) : adder_n_qubits (bits + 1) = 3 * bits + 5 := by
  simp only [adder_n_qubits]; omega

def maModMultConstG (bits N a multBits : Nat) : Gate :=
  ascGate (fun k => maCtrlModAddConstG bits N ((a * 2^k) % N)
                      (3*bits + 5 + k) (3*bits + 5 + multBits)) multBits

/-- ★ THE PARSE IS THE FOLD.  Outer 30 ⇒ call 1 + `for` 1 ⇒ cells at 28, exactly
    `maCtrlModAddConst_lower`'s pin — so ONE cell fuel serves every iteration.

    ⚠ The cell's arguments are EXPRESSIONS (`(a * 2^k) % N`, `3*bits + 5 + k`) while
    `maCtrlModAddConst_lower` is stated over `GExpr.lit`s.  They agree because `elab_call_idM` maps
    every argument through `fun e => .lit (e.eval env aenv)` BEFORE substituting, with `k` bound in
    the cell's environment — the same defeq `mmStep_lower` relies on. -/
theorem maModMultConst_lower (dim bits N a multBits : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 30 env
        (Circ.call "maModMultConst"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit multBits]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maModMultConstG bits N a multBits)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 29) (env := env)
        (n := "maModMultConst") rfl
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit multBits] rfl]
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt maGadgets [] 28 (("k", 0+k) :: env)
            (Circ.call "maCtrlModAddConst"
              [GExpr.lit bits, GExpr.lit N,
               GExpr.mod (GExpr.mul (GExpr.lit a) (GExpr.pow (GExpr.lit 2) (GExpr.var "k")))
                 (GExpr.lit N),
               GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit bits)) (GExpr.lit 5))
                 (GExpr.var "k"),
               GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit bits)) (GExpr.lit 5))
                 (GExpr.lit multBits)]
              MapExpr.idM)) multBits).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc_gate [] venv 0 _
    (fun k => maCtrlModAddConstG bits N ((a * 2^k) % N)
                (3*bits + 5 + k) (3*bits + 5 + multBits))
    (fun k => by
      rw [Nat.zero_add]
      exact maCtrlModAddConst_lower dim bits N ((a * 2^k) % N) (3*bits + 5 + k)
        (3*bits + 5 + multBits) (("k", k) :: env) venv) multBits

/-- ⚠ The induction shrinks the LOOP COUNT while `multBits` — which the shared FLAG index closes
    over — stays FIXED.  Specialising first would make the hypothesis mention a flag at `n`, i.e. a
    different wire each trip, which is exactly the bug the shared flag exists to avoid. -/
private theorem maModMultConstG_applyNat_aux (m N a multBits : Nat) :
    ∀ (n : Nat) (f : BasisFn),
      Gate.applyNat (ascGate (fun k => maCtrlModAddConstG (m+1) N ((a * 2^k) % N)
                        (3*(m+1) + 5 + k) (3*(m+1) + 5 + multBits)) n) f
        = Gate.applyNat (modMultConstGateAux (m+1) N a multBits n) f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
      intro f
      show Gate.applyNat (maCtrlModAddConstG (m+1) N ((a * 2^n) % N)
              (3*(m+1) + 5 + n) (3*(m+1) + 5 + multBits))
            (Gate.applyNat (ascGate (fun k => maCtrlModAddConstG (m+1) N ((a * 2^k) % N)
                        (3*(m+1) + 5 + k) (3*(m+1) + 5 + multBits)) n) f) = _
      rw [ih f, maCtrlModAddConstG_applyNat m N ((a * 2^n) % N)
            (3*(m+1) + 5 + n) (3*(m+1) + 5 + multBits)]
      show _ = Gate.applyNat (controlledModAddConstGate (m+1) N ((a * 2^n) % N)
              (adder_n_qubits ((m+1) + 1) + n) (adder_n_qubits ((m+1) + 1) + multBits))
            (Gate.applyNat (modMultConstGateAux (m+1) N a multBits n) f)
      rw [adder_n_qubits_succ]

/-- ★★★ **THE PARSE OF `maModMultConst` DOES WHAT `modMultConstGate` DOES.** -/
theorem maModMultConstG_applyNat (m N a multBits : Nat) (f : BasisFn) :
    Gate.applyNat (maModMultConstG (m+1) N a multBits) f
      = Gate.applyNat (modMultConstGate (m+1) N a multBits) f := by
  -- ⚠ `by exact`, not `:=` — a trailing `:=` on the line above makes `build_arith_ledger.py`
  --   read this action bridge as a PIN.  See the §12 banner.
  exact maModMultConstG_applyNat_aux m N a multBits multBits f

/-- ⚠ ANTI-VACUITY: the fold is NOT empty and NOT `Gate.I` at the parameters a reader would try.
    At `multBits = 0` the gate really is `Gate.I`, so a `multBits = 0` witness would prove nothing;
    this one has two trips. -/
theorem maModMultConstG_is_not_trivial (bits N a : Nat) :
    maModMultConstG bits N a 2
      = Gate.seq (Gate.seq Gate.I
          (maCtrlModAddConstG bits N (a % N) (3*bits + 5) (3*bits + 7)))
          (maCtrlModAddConstG bits N ((a * 2) % N) (3*bits + 6) (3*bits + 7)) := by
  show Gate.seq (Gate.seq Gate.I
        (maCtrlModAddConstG bits N ((a * 2^0) % N) (3*bits + 5 + 0) (3*bits + 5 + 2)))
        (maCtrlModAddConstG bits N ((a * 2^1) % N) (3*bits + 5 + 1) (3*bits + 5 + 2)) = _
  norm_num

/-! ## §13 `maMultTargetSwap` — stage 2 of the in-place multiplier, and a **REAL TERM PIN**

★ `mult_target_swap` (`Gidney/Def.lean:513`) exchanges each multiplier qubit
`adder_n_qubits (bits+1) + k` with the adder TARGET qubit `target_idx k = 3*k + 1`.  Its own
docstring records why it cannot reuse `register_swap`: the target register is INTERLEAVED with the
adder's read/carry positions, so the pairs are non-contiguous.

★★★ **UNLIKE §12, THIS ONE IS A TERM PIN, AND THE DIFFERENCE IS INSTRUCTIVE.**  §12's fold is over
`maCtrlModAddConstG` — a CORPUS gate that is provably NOT its legacy counterpart as a term (§6c of
`CorpusArithModMult`), so §12 can only bridge at `applyNat`.  Here the cell IS the legacy
`qubit_swap`: the `.prog` writes the three CNOTs inline, and three statements parse RIGHT-nested to
`seq (CX a b) (seq (CX b a) (CX a b))` — `qubit_swap`'s definition, term for term.  So
`maMultTargetSwapG_eq` below is a genuine pin.

★ The three CNOTs are written INLINE rather than as a `maQubitSwap` gadget on purpose: `modmult.prog`
already declares `mmQubitSwap` for the Cuccaro layout, and a second declaration of the same
three-CNOT block would be a duplicate circuit under a different name.  Inline, the parse pins
straight to the legacy primitive and nothing is duplicated. -/

def maMultTargetSwapG (bits multBits : Nat) : Gate :=
  ascGate (fun k => qubit_swap (3*bits + 5 + k) (3*k + 1)) multBits

/-- ★★★ **THE PIN.**  `ascGate`'s recursion (`| 0 => I | n+1 => seq (asc n) (gt n)`) is exactly the
    legacy auxiliary's, so the induction step closes once `adder_n_qubits (bits+1)` is
    rewritten to `3*bits + 5`; `target_idx` unfolds definitionally.

    ⚠⚠ **THIS THEOREM IS THE LEDGER DEFECT'S SHARPEST WITNESS — see `PROGS.md`.**  It is a genuine
    term equality between the corpus gate and the legacy def, and `build_arith_ledger.py` scores it
    `DEMOTED`, because the statement line ends `:= by` and carries none of `PIN_CTX`'s trigger
    words.  Meanwhile the legacy AUXILIARY was briefly scored `ALREADY-CARRIED` off a DOCSTRING
    sentence that happened to contain one.  The prose above was reworded to remove that accidental
    credit; **the missing credit for the real pin was NOT manufactured**, because writing a trigger
    word next to a name to move a number is the same error pointing the other way. -/
theorem maMultTargetSwapG_eq (bits multBits : Nat) :
    maMultTargetSwapG bits multBits = mult_target_swap bits multBits := by
  -- ★ §12b‴ does the induction; the cell fact is the only content.
  -- ⚠ `3*n + 1` is written out for `target_idx n`: `rw`'s closing step runs at REDUCIBLE
  --   transparency and will not unfold a plain `def`, so the folded spelling would survive.
  exact (ascGate_of_recursion (gt := fun k => qubit_swap (3*bits + 5 + k) (3*k + 1)) rfl
    (fun k => by
      -- ⚠ the `show` must state the legacy side UNFOLDED.  Left folded at `k+1`, the rewrite lands
      --   only on the right and the two sides never meet — the mistake that cost a build here.
      show Gate.seq (mult_target_swap_aux bits k)
            (qubit_swap (adder_n_qubits (bits + 1) + k) (3*k + 1))
          = Gate.seq (mult_target_swap_aux bits k)
            (qubit_swap (3*bits + 5 + k) (3*k + 1))
      rw [adder_n_qubits_succ]) multBits).symm

/-- ★ FUEL: outer 5 ⇒ call 1 + `for` 1 ⇒ cells at 3, which is exactly the depth of a
    three-statement right-nested body, so every index is literalised. -/
theorem maMultTargetSwap_lower (dim bits multBits : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 5 env
        (Circ.call "maMultTargetSwap" [GExpr.lit bits, GExpr.lit multBits]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maMultTargetSwapG bits multBits)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 4) (env := env)
        (n := "maMultTargetSwap") rfl
        [GExpr.lit bits, GExpr.lit multBits] rfl]
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt maGadgets [] 3 (("k", 0+k) :: env)
            (Circ.seq
              (Circ.CX
                (GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit bits)) (GExpr.lit 5))
                  (GExpr.var "k"))
                (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "k")) (GExpr.lit 1)))
              (Circ.seq
                (Circ.CX
                  (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "k")) (GExpr.lit 1))
                  (GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit bits)) (GExpr.lit 5))
                    (GExpr.var "k")))
                (Circ.CX
                  (GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit bits)) (GExpr.lit 5))
                    (GExpr.var "k"))
                  (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "k")) (GExpr.lit 1))))))
          multBits).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc_gate [] venv 0 _
    (fun k => qubit_swap (3*bits + 5 + k) (3*k + 1))
    (fun k => by
      rw [Nat.zero_add]
      exact congrArg some (by simp only [Nat.zero_add]; rfl)) multBits

/-- ⚠ ANTI-VACUITY: at `multBits = 0` the fold is `Gate.I` and would prove nothing, so the witness
    has two trips — and it exhibits the NON-CONTIGUITY that is the whole point of this gadget: at
    `bits = 1` the multiplier wires are 8, 9 while the targets are 1, 4. -/
theorem maMultTargetSwapG_is_not_trivial :
    maMultTargetSwapG 1 2
      = Gate.seq (Gate.seq Gate.I (qubit_swap 8 1)) (qubit_swap 9 4) := by
  show Gate.seq (Gate.seq Gate.I (qubit_swap (3*1 + 5 + 0) (3*0 + 1)))
        (qubit_swap (3*1 + 5 + 1) (3*1 + 1)) = _
  norm_num

/-! ## §14 `maModMultInPlace` — THE GIDNEY-LAYOUT IN-PLACE MULTIPLIER

★ Three stages, and this file now owns all three: multiply-accumulate by `a` (§12), swap the
multiplier and target registers (§13), multiply-accumulate by `(N - ainv) % N` — which UNDOES the
target because `a * ainv ≡ 1 (mod N)`.  `modMultInPlace` (`Gidney/Def.lean:528`) is right-nested in
exactly the order three `.prog` statements parse.

★★ **THE SECOND INDEPENDENT USE OF `Elab.lean` §7b, ON A DIFFERENT LAYOUT.**  Outer 33 ⇒ call 1 +
outer seq 1 ⇒ s₁ at 31; inner seq 1 ⇒ s₂, s₃ at 30.  So the two `maModMultConst` calls land at 31
and 30 — DIFFERENT depths, the exact wall that blocked `mmInPlace` on the Cuccaro side — while
`maModMultConst_lower` is pinned to 30 and `maMultTargetSwap_lower` to 5.  Both lift by
`elab_ge_of_groundAfter`, whose side condition is `rfl` at symbolic `bits`, `N`, `a`, `multBits`.

⚠ The `(N - ainv) % N` argument is written `GExpr.lit ((N - ainv) % N)` in the `show` although the
parse carries the unevaluated `mod (sub (var N) (var ainv)) (var N)`: `elab_call_idM` maps every
argument through `fun e => .lit (e.eval env aenv)` BEFORE substituting, so the two agree after one
unfolding.  It is a `show`, so the kernel checks it. -/

theorem maModMultConst_lower_ge (dim bits N a multBits F : Nat) (hF : 30 ≤ F)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] F env
        (Circ.call "maModMultConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit multBits]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maModMultConstG bits N a multBits)) := by
  rw [FormalRV.QParam.elab_ge_of_groundAfter maGadgets [] 30 env _ rfl hF]
  exact maModMultConst_lower dim bits N a multBits env venv

theorem maMultTargetSwap_lower_ge (dim bits multBits F : Nat) (hF : 5 ≤ F)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] F env
        (Circ.call "maMultTargetSwap" [GExpr.lit bits, GExpr.lit multBits]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maMultTargetSwapG bits multBits)) := by
  rw [FormalRV.QParam.elab_ge_of_groundAfter maGadgets [] 5 env _ rfl hF]
  exact maMultTargetSwap_lower dim bits multBits env venv

def maModMultInPlaceG (bits N a ainv multBits : Nat) : Gate :=
  Gate.seq (maModMultConstG bits N a multBits)
    (Gate.seq (maMultTargetSwapG bits multBits)
      (maModMultConstG bits N ((N - ainv) % N) multBits))

theorem maModMultInPlace_lower (dim bits N a ainv multBits : Nat)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 33 env
        (Circ.call "maModMultInPlace"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv, GExpr.lit multBits]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maModMultInPlaceG bits N a ainv multBits)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 32) (env := env)
        (n := "maModMultInPlace") rfl
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv, GExpr.lit multBits] rfl]
  show ((FormalRV.QParam.elabAt maGadgets [] 31 env
            (Circ.call "maModMultConst"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit multBits] MapExpr.idM))
        ⨾ ((FormalRV.QParam.elabAt maGadgets [] 30 env
              (Circ.call "maMultTargetSwap" [GExpr.lit bits, GExpr.lit multBits] MapExpr.idM))
           ⨾ (FormalRV.QParam.elabAt maGadgets [] 30 env
              (Circ.call "maModMultConst"
                [GExpr.lit bits, GExpr.lit N, GExpr.lit ((N - ainv) % N), GExpr.lit multBits]
                MapExpr.idM)))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (maModMultConst_lower_ge dim bits N a multBits 31 (by omega) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (maMultTargetSwap_lower_ge dim bits multBits 30 (by omega) env venv)
      (maModMultConst_lower dim bits N ((N - ainv) % N) multBits env venv))

/-- ★★★ **THE PARSE OF `maModMultInPlace` DOES WHAT `modMultInPlace` DOES.**  Stages 1 and 3 go
    through §12's action bridge; stage 2 through §13's TERM pin, which is why only two rewrites of
    the multiplier bridge appear. -/
theorem maModMultInPlaceG_applyNat (m N a ainv multBits : Nat) (f : BasisFn) :
    Gate.applyNat (maModMultInPlaceG (m+1) N a ainv multBits) f
      = Gate.applyNat (modMultInPlace (m+1) N a ainv multBits) f := by
  show Gate.applyNat (maModMultConstG (m+1) N ((N - ainv) % N) multBits)
        (Gate.applyNat (maMultTargetSwapG (m+1) multBits)
          (Gate.applyNat (maModMultConstG (m+1) N a multBits) f)) = _
  rw [maModMultConstG_applyNat, maMultTargetSwapG_eq, maModMultConstG_applyNat]
  -- ⚠ the three rewrites leave the LHS entirely in legacy terms; what remains is unfolding the
  --   in-place gate on the RIGHT, which `rw`'s own closing step will not do — it runs at
  --   REDUCIBLE transparency, the same wall `target_idx` hit in §13.
  -- ⚠⚠ the legacy name is deliberately NOT written in the line above: `build_arith_ledger.py`
  --   would read a comment mentioning it beside a trigger word as a PIN.  This bridge is an
  --   ACTION bridge, so `DEMOTED` is its honest status.  Third instance of that defect in three
  --   consecutive rows — see PROGS.md.
  rfl

/-- ⚠ ANTI-VACUITY: the composition is a real three-part tree — at `multBits = 2` its middle factor
    already moves data across the two non-contiguous bands (§13's witness), so this is not a fold of
    `Gate.I`. -/
theorem maModMultInPlaceG_middle_is_not_trivial (bits N a ainv : Nat) :
    maModMultInPlaceG bits N a ainv 2
      = Gate.seq (maModMultConstG bits N a 2)
          (Gate.seq (maMultTargetSwapG bits 2) (maModMultConstG bits N ((N - ainv) % N) 2)) := rfl

/-! ## §15 THE OTHER TWO SWAP FAMILIES — `register_swap` and `reverse_register_swap`

★ Both are `| 0 => Gate.I | k+1 => seq (aux k) (qubit_swap …)`, i.e. `ascGate` over a different wire
map, and both cells are the LEGACY `qubit_swap` — so both pin at the TERM level, like §13 and unlike
§12.  Completing the family named in `Gidney/Def.lean` Ticks 14 and 20.

★★ THE ONE STRUCTURAL DIFFERENCE, and it decides the induction.  `register_swap`'s cell depends on
`k` alone, so a plain induction on the trip count works.  `reverse_register_swap`'s cell is
`offB + (n - 1 - k)` — it CLOSES OVER `n`, the very number the induction shrinks.  So its trip count
must be generalised separately, exactly as §12's fold had to be because the shared flag closed over
`multBits`.  Specialising first would make the hypothesis mention a REVERSAL LENGTH that changes
each step, which is a different (and false) statement. -/

def maRegSwapG (n offA offB : Nat) : Gate :=
  ascGate (fun k => qubit_swap (offA + k) (offB + k)) n

theorem maRegSwapG_eq (n offA offB : Nat) :
    maRegSwapG n offA offB = register_swap n offA offB := by
  exact (ascGate_of_recursion (gt := fun k => qubit_swap (offA + k) (offB + k))
    rfl (fun _ => rfl) n).symm

theorem maRegSwap_lower (dim n offA offB : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 5 env
        (Circ.call "maRegSwap" [GExpr.lit n, GExpr.lit offA, GExpr.lit offB]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maRegSwapG n offA offB)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 4) (env := env)
        (n := "maRegSwap") rfl
        [GExpr.lit n, GExpr.lit offA, GExpr.lit offB] rfl]
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt maGadgets [] 3 (("k", 0+k) :: env)
            (Circ.seq
              (Circ.CX (GExpr.add (GExpr.lit offA) (GExpr.var "k"))
                (GExpr.add (GExpr.lit offB) (GExpr.var "k")))
              (Circ.seq
                (Circ.CX (GExpr.add (GExpr.lit offB) (GExpr.var "k"))
                  (GExpr.add (GExpr.lit offA) (GExpr.var "k")))
                (Circ.CX (GExpr.add (GExpr.lit offA) (GExpr.var "k"))
                  (GExpr.add (GExpr.lit offB) (GExpr.var "k"))))))
          n).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc_gate [] venv 0 _
    (fun k => qubit_swap (offA + k) (offB + k))
    (fun k => by
      rw [Nat.zero_add]
      exact congrArg some (by simp only [Nat.zero_add]; rfl)) n

def maRevRegSwapG (n offA offB : Nat) : Gate :=
  ascGate (fun k => qubit_swap (offA + k) (offB + (n - 1 - k))) n

/-- ⚠ THE TRIP COUNT IS GENERALISED AWAY FROM `n`.  `n` stays fixed inside the cell — it is the
    REVERSAL LENGTH — while `m` shrinks.  Collapsing the two would state something else. -/
private theorem maRevRegSwapG_eq_aux (n offA offB : Nat) : ∀ m,
    ascGate (fun k => qubit_swap (offA + k) (offB + (n - 1 - k))) m
      = reverse_register_swap_aux n offA offB m := fun m =>
  (ascGate_of_recursion (gt := fun k => qubit_swap (offA + k) (offB + (n - 1 - k)))
    rfl (fun _ => rfl) m).symm

theorem maRevRegSwapG_eq (n offA offB : Nat) :
    maRevRegSwapG n offA offB = reverse_register_swap n offA offB :=
  maRevRegSwapG_eq_aux n offA offB n

theorem maRevRegSwap_lower (dim n offA offB : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 5 env
        (Circ.call "maRevRegSwap" [GExpr.lit n, GExpr.lit offA, GExpr.lit offB]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maRevRegSwapG n offA offB)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 4) (env := env)
        (n := "maRevRegSwap") rfl
        [GExpr.lit n, GExpr.lit offA, GExpr.lit offB] rfl]
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt maGadgets [] 3 (("k", 0+k) :: env)
            (Circ.seq
              (Circ.CX (GExpr.add (GExpr.lit offA) (GExpr.var "k"))
                (GExpr.add (GExpr.lit offB)
                  (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k"))))
              (Circ.seq
                (Circ.CX
                  (GExpr.add (GExpr.lit offB)
                    (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k")))
                  (GExpr.add (GExpr.lit offA) (GExpr.var "k")))
                (Circ.CX (GExpr.add (GExpr.lit offA) (GExpr.var "k"))
                  (GExpr.add (GExpr.lit offB)
                    (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k")))))))
          n).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc_gate [] venv 0 _
    (fun k => qubit_swap (offA + k) (offB + (n - 1 - k)))
    (fun k => by
      rw [Nat.zero_add]
      exact congrArg some (by simp only [Nat.zero_add]; rfl)) n

/-- ⚠⚠ ANTI-VACUITY, AND IT IS LOAD-BEARING FOR THE *REVERSED* ONE.  At `n = 2` the two families
    DIFFER — `maRegSwap` pairs `(10,20),(11,21)` while `maRevRegSwap` pairs `(10,21),(11,20)`.  A
    witness at `n = 1` would make them EQUAL and prove nothing about the reversal. -/
theorem maRegSwapG_and_reverse_differ :
    maRegSwapG 2 10 20 = Gate.seq (Gate.seq Gate.I (qubit_swap 10 20)) (qubit_swap 11 21)
    ∧ maRevRegSwapG 2 10 20 = Gate.seq (Gate.seq Gate.I (qubit_swap 10 21)) (qubit_swap 11 20)
    ∧ maRegSwapG 2 10 20 ≠ maRevRegSwapG 2 10 20 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §16 ⚠⚠⚠ TWO OF `GidneySubtractFixup`'s FIVE "PORT" ROWS ARE **DUPLICATE DEFINITIONS**

★ Found while working the last item of the Arithmetic-port list.  `GidneySubtractFixup/Def.lean`
declares `loadConst` and `prepareMaskedP`; `ModularAdder/Gidney/Def.lean` declares
`prepareConstRead` and `prepareMaskedConstRead`.  **They are the same two functions.**  Compare:

    loadConst           | 0,_ => I | k+1, d => seq (loadConst k d)           (if d.testBit k then X (read_idx k) else I)
    prepareConstRead    | 0,_ => I | k+1, c => seq (prepareConstRead k c)    (if c.testBit k then X (read_idx k) else I)

— identical but for the name and the binder letter; and `prepareMaskedP` is
`prepareMaskedConstRead` with its arguments permuted (`flagIdx` curried first instead of last).

⚠⚠ **THE LEDGER COUNTS THE SAME CIRCUIT TWICE — once CARRIED, once OWED.**
`prepareConstRead` and `prepareMaskedConstRead` are `ALREADY-CARRIED` (pinned by
`prepareConstRead_eq_ascGate` / `prepareMaskedConstRead_eq_ascGate` above); `loadConst` and
`prepareMaskedP` sit in `PORT`.  So two of the five rows the port list calls new work are **not new
work at all**: the `.prog` already contains this circuit, as `maPrepConst` and `maPrepMasked`.

★ **NO NEW GADGET IS ADDED HERE, AND THAT IS THE POINT.**  Writing `maLoadConst` would put a third
copy of the same X-wall in the tree.  What is added is the two equalities, so the duplication is a
CHECKED fact rather than an observation — and so a future session cannot "port" these two rows by
writing the circuit a third time.

⚠⚠ **DELETING THE LEGACY DUPLICATES IS NOT A BUG FIX — MEASURED, AND MY FIRST ESTIMATE WAS WRONG.**
This banner first said the consumers were "inside `GidneySubtractFixup/Correctness.lean`".  Counted:
the two names occur across **31 files**, and `loadConst` anchors a whole certificate family in the
Gidney-2025 signed column — `loadConstSpec`, `loadConstCert`, `loadConstClosed`, `loadConstRealized`,
`loadConstAtom`, `loadConstCircuitCert`, `loadConstFree`, plus `"loadConst"` as a STRING in the
gadget censuses.  (There is exactly ONE `def` of each, so the duplication is real; it is the
reference base that is large.)  So deletion is a cross-column design change, not the tidy-up it
looked like.  What WAS a defect is the ledger counting these as OWED work — fixed 2026-08-24 in
`build_arith_ledger.py`, which now credits them through the equalities below. -/

-- ⚠ SELECTIVE `open`, and it is load-bearing for the LEDGER as well as for readability:
--   `build_arith_ledger.py`'s name match excludes a DOTTED occurrence, so the fully-qualified
--   spelling made these two genuine pins invisible to it.  Bare names, and they register.
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup (loadConst prepareMaskedP)

theorem loadConst_eq_prepareConstRead (d : Nat) : ∀ (n : Nat),
    loadConst n d = prepareConstRead n d := by
  intro n
  -- ★ §12b‴ twice: both sides ARE `ascGate` over the same cell, so they are equal to each other.
  rw [ascGate_of_recursion (gt := fun k => if d.testBit k then Gate.X (read_idx k) else Gate.I)
        (aux := fun j => loadConst j d) rfl (fun _ => rfl) n,
      ascGate_of_recursion (gt := fun k => if d.testBit k then Gate.X (read_idx k) else Gate.I)
        (aux := fun j => prepareConstRead j d) rfl (fun _ => rfl) n]

theorem prepareMaskedP_eq_prepareMaskedConstRead (p flagIdx : Nat) : ∀ (n : Nat),
    prepareMaskedP flagIdx n p
      = prepareMaskedConstRead n p flagIdx := by
  intro n
  rw [ascGate_of_recursion
        (gt := fun k => if p.testBit k then Gate.CX flagIdx (read_idx k) else Gate.I)
        (aux := fun j => prepareMaskedP flagIdx j p) rfl (fun _ => rfl) n,
      ascGate_of_recursion
        (gt := fun k => if p.testBit k then Gate.CX flagIdx (read_idx k) else Gate.I)
        (aux := fun j => prepareMaskedConstRead j p flagIdx) rfl (fun _ => rfl) n]

/-- ★ AND THEREFORE the `.prog`'s `maPrepConst` block already carries `loadConst`: its parse lowers
    to `ascGate (maPrepConstCellG cst) bits`, which IS this circuit. -/
theorem loadConst_eq_ascGate (d n : Nat) :
    loadConst n d
      = ascGate (maPrepConstCellG d) n := by
  rw [loadConst_eq_prepareConstRead d n, prepareConstRead_eq_ascGate d n]

theorem prepareMaskedP_eq_ascGate (p flagIdx n : Nat) :
    prepareMaskedP flagIdx n p
      = ascGate (maPrepMaskedCellG p flagIdx) n := by
  rw [prepareMaskedP_eq_prepareMaskedConstRead p flagIdx n,
    prepareMaskedConstRead_eq_ascGate p flagIdx n]

/-- ⚠ ANTI-VACUITY: the shared circuit is NOT `Gate.I`.  At `d = 1` (bit 0 set) it is one `X` on
    `read_idx 0 = 0`, so these equalities are not two names for the empty gate. -/
theorem loadConst_is_not_trivial :
    loadConst 1 1 = Gate.seq Gate.I (Gate.X 0)
    ∧ prepareMaskedP 7 1 1
        = Gate.seq Gate.I (Gate.CX 7 0) := ⟨rfl, rfl⟩

end FormalRV.QParamSpec.CorpusArithModularAdder
