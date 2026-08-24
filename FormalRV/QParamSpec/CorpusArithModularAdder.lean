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

-- ⚠⚠ **THE `show`-BASED DEFEQ ROUTE DOES NOT SCALE, AND THIS ROW IS WHERE IT SHOWS.**  `maAddConst`
--   (fuel 20, three statements) elaborates inside the DEFAULT 200k heartbeats.  `maSubConst` is a
--   ONE-line wrapper one step above it and needs **4,000,000** — 20× — because the `show` forces
--   `elabAt` to whnf through both gadget bodies at once.  1M was NOT enough; measured, not guessed.
-- ★ THE SCALABLE ROUTE IS `FormalRV.QParam.elab_call_idM` (`QParam/Elab.lean:278`), which takes the
--   lookup as an explicit hypothesis and rewrites ONE call at a time instead of whnf-ing the whole
--   tree.  It costs a transcribed `GadgetDef` per row, which is why it was not used here — but the
--   NEXT wrapper family (`ModMult`, `Windowed`) should start there rather than raise this number.
set_option maxHeartbeats 4000000 in
theorem maSubConst_lower (dim bits N : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 21 env
        (Circ.call "maSubConst" [GExpr.lit bits, GExpr.lit N] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gateCom dim (maSubConstG bits N)) := by
  show (FormalRV.QParam.elabAt maGadgets [] 20 env
          (Circ.call "maAddConst" [GExpr.lit bits, GExpr.lit (2^bits - N)]
            MapExpr.idM)).toBaseCom [] dim venv 0 = _
  exact maAddConst_lower dim bits (2^bits - N) env venv

theorem maSubConstG_applyNat (m N : Nat) (f : BasisFn) :
    Gate.applyNat (maSubConstG (m+2) N) f
      = Gate.applyNat (subConstGate (m+2) N) f :=
  maAddConstG_applyNat m (2^(m+2) - N) f

end FormalRV.QParamSpec.CorpusArithModularAdder
