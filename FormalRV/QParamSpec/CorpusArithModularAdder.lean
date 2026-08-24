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

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.CorpusArithGidney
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

/-- ⚠ ANTI-DRIFT: 25 = the file's own 10 gadgets plus the 15 it reads through
    `use ../Adder/gidney.prog`.  A gadget added on either side breaks the build here. -/
theorem maGadgets_count : maGadgets.length = 25 := rfl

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
    prepareConstRead n cst = ascGate (maPrepConstCellG cst) n := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      show Gate.seq (prepareConstRead m cst) _ = Gate.seq (ascGate _ m) _
      rw [ih]
      unfold maPrepConstCellG read_idx
      -- ⚠ `by_cases` alone closes BOTH branches: it reduces the `if` on each side to the same
      --   gate, so the goal is already `rfl`-true and an `if_pos`/`if_neg` rewrite finds nothing.
      by_cases hb : Nat.testBit cst m
      · rfl
      · rfl

/-- ★★★★★ …and the masked CX-cascade likewise. -/
theorem prepareMaskedConstRead_eq_ascGate (N flag : Nat) : ∀ n : Nat,
    prepareMaskedConstRead n N flag = ascGate (maPrepMaskedCellG N flag) n := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      show Gate.seq (prepareMaskedConstRead m N flag) _ = Gate.seq (ascGate _ m) _
      rw [ih]
      unfold maPrepMaskedCellG read_idx
      by_cases hb : Nat.testBit N m
      · rfl
      · rfl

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
(10 own + 15 read through `use ../Adder/gidney.prog`), and `elabAt` recurses with the WHOLE list,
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

end FormalRV.QParamSpec.CorpusArithModularAdder
