import FormalRV.Arithmetic.Corpus.CorpusArithGidney
-- §16 only: the two `GidneySubtractFixup` defs that duplicate this file's prep walls.
import FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.Def
import FormalRV.Arithmetic.ModularAdder.Gidney.Correctness

/-!
# The modular addition of a constant

The program `maModAddConst` lowered to gates, the encoding of its registers, and its proved row.
`CorpusArithModularAdder` continues with the controlled addition and the in-place multiplier.
-/

namespace FormalRV.QParamSpec.CorpusArithModularAdder

open FormalRV.QParamSpec.Meaning
open FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.QParamSpec.BasisRail
open FormalRV.Arithmetic.Corpus
open FormalRV.QParamSpec.CorpusArithGidney
open FormalRV.Arithmetic

/-! ## §1 The file, as a parse -/

prog_env maGadgets from "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog"
qparmspec_defs maDefs from "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog"

qparmspec_def maPrepConstReq from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maPrepConst"
qparmspec_def maModAddConstReq from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maModAddConst"
qparmspec_def maCtrlModAddConstReq from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maCtrlModAddConst"

/-- Anti-drift: 30 = the file's own 15 gadgets plus the 15 it reads through
    `use ../RippleCarryAdder/gidney.prog`.  A gadget added on either side breaks the build here. -/
theorem maGadgets_count : maGadgets.length = 30 := rfl

theorem maModAddConstReq_present :
    (maModAddConstReq.assumes.isSome && maModAddConstReq.ensures.isSome) = true := rfl
theorem maCtrlModAddConstReq_present :
    (maCtrlModAddConstReq.assumes.isSome && maCtrlModAddConstReq.ensures.isSome) = true := rfl

/-! ## §2 The two read-register preparations — both uniform, so both are `ascGate`

`prepareConstRead` and `prepareMaskedConstRead` (`FormalRV/Arithmetic/ModularAdder/Gidney/Def.lean`)
are both written `| 0 => I | k+1 => seq (prev) (cell k)` — the uniform ascending recursion, which is
exactly `BasisRail` §12b′'s `ascGate`.  So each bridge is an induction whose step is `rfl`, and
the lowering is one call to `toBaseCom_unrollAsc_gate`.

Contrast `RippleCarryAdderDef.lean`'s three cascades, whose special case at `1` breaks the fold
(§12b′).  -/

def maPrepConstCellG (cst k : Nat) : Gate :=
  if Nat.testBit cst k then Gate.X (3*k) else Gate.I

def maPrepMaskedCellG (N flag k : Nat) : Gate :=
  if Nat.testBit N k then Gate.CX flag (3*k) else Gate.I

/-- the library X-wall is `ascGate` at the const cell. -/
theorem prepareConstRead_eq_ascGate (cst : Nat) : ∀ n : Nat,
    prepareConstRead n cst = ascGate (maPrepConstCellG cst) n :=
  -- §12b‴: the induction is the rail's; only the cell fact is this family's.
  -- `by_cases` alone closes both branches — it reduces the `if` on each side to the same gate,
  --   so the goal is already `rfl`-true and an `ite_eq_left`/`ite_eq_right` rewrite would find
  --   nothing.
  ascGate_of_recursion rfl (fun k => by
    cases hb : Nat.testBit cst k <;>
      simp [prepareConstRead, maPrepConstCellG, read_idx, hb])

/-- …and the masked CX-cascade likewise. -/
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
    rw [ite_eq_left hbit, FormalRV.QParam.elab_ite, hp]
    exact congrArg some (by simp only [Nat.zero_add]; rfl)
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "k")).eval (("k", k) :: env) [] = false := by
      simpa using! hbit
    rw [ite_eq_right hbit, FormalRV.QParam.elab_ite, hp]
    rfl

/-- **The parse of `maPrepConst` is `prepareConstRead`.** -/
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
    rw [ite_eq_left hbit, FormalRV.QParam.elab_ite, hp]
    exact congrArg some (by simp only [Nat.zero_add]; rfl)
  · have hp : (GPred.testBit (GExpr.lit Nc) (GExpr.var "k")).eval (("k", k) :: env) []
        = false := by simpa using! hbit
    rw [ite_eq_right hbit, FormalRV.QParam.elab_ite, hp]
    rfl

/-- **The parse of `maPrepMasked` is `prepareMaskedConstRead`.** -/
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

/-! ## §3 The environment question — `maGadgets` is not `gidGadgets`

Every lowering in `CorpusArithGidney` is stated for `gidGadgets`.  This file parses `maGadgets`
(15 own + 15 read through `use ../RippleCarryAdder/gidney.prog`), and `elabAt` recurses with the
whole list, so a `gidAdder` lowering does not transfer for free: `List.find?` returns the first
match, and the two lists are not the same list.  Settle it by `rfl` before building anything on
top. -/

/-- The two environments give the same definition of `gidAdder`. -/
theorem gidAdder_lookup_agrees :
    maGadgets.find? (fun g => g.name == "gidAdder")
      = gidGadgets.find? (fun g => g.name == "gidAdder") := by
  rfl

/-- **And the whole elaboration agrees — at a *concrete* fuel.**  `N` and `env` stay
symbolic; only the fuel must be a numeral, because `elabAt` recurses on it and cannot reduce under
a variable.  That is the whole obstruction, and it is why every row below is stated at a numeral.

The version for every fuel is not provable by `rfl`: it needs a reachability hypothesis, since
`maGadgets` has 10 names that `gidGadgets` lacks and `find?` returns `none` for them. A numeral
suffices for every row this file states. -/
theorem gidAdder_env_agrees_at17 (N : Nat) (env : List (String × Nat)) :
    FormalRV.QParam.elabAt maGadgets [] 17 env
        (Circ.call "gidAdder" [GExpr.lit N] MapExpr.idM)
      = FormalRV.QParam.elabAt gidGadgets [] 17 env
        (Circ.call "gidAdder" [GExpr.lit N] MapExpr.idM) := by
  rfl

/-! ## §4 `maAddConst` — three statements, two `toBaseCom_seq`s, one environment bridge

`addConstGate` (`FormalRV/Arithmetic/ModularAdder/Gidney/Def.lean`) is itself written right-nested,
`seq prep (seq adder prep)` — the same shape the three-statement body parses to.  So unlike the
adder itself (§2b), no re-association is needed here: the two differ only in the middle sub-gate,
and `gidAdderG_applyNat` already bridges that. -/

def maAddConstG (bits cst : Nat) : Gate :=
  Gate.seq (prepareConstRead bits cst)
    (Gate.seq (gidAdderG bits) (prepareConstRead bits cst))

/-- **The parse of `maAddConst` is `addConstGate`'s shape.**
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

/-- **…and its action is `addConstGate`'s.**  Only the middle sub-gate differs, and
`gidAdderG_applyNat` bridges it.

`m+2`, not `n` — `gidney_adder_full_faithful_no_measurement_patched` is `Gate.I` at `0` and `1`
while the `.prog`'s loop is uniform, so the two genuinely disagree below 2.  Stating this at `n`
would be false; §2b of `CorpusArithGidney` records the same boundary. -/
theorem maAddConstG_applyNat (m cst : Nat) (f : BasisFn) :
    Gate.applyNat (maAddConstG (m+2) cst) f
      = Gate.applyNat (addConstGate (m+2) cst) f := by
  show Gate.applyNat (prepareConstRead (m+2) cst)
        (Gate.applyNat (gidAdderG (m+2))
          (Gate.applyNat (prepareConstRead (m+2) cst) f)) = _
  rw [gidAdderG_applyNat m _]
  rfl

/-! ## §5 `maSubConst` — one statement, and the library is a definition not a construction

`subConstGate bits N = addConstGate bits (2^bits - N)`
(`FormalRV/Arithmetic/ModularAdder/Gidney/Def.lean`) — literally a `def` in terms of the previous
one, so the row is `maAddConst_lower` at a shifted argument and nothing more.  A single-statement
body costs one `.seq`-free step: outer `21`, call 1 ⇒ body at `20`. -/

def maSubConstG (bits N : Nat) : Gate := maAddConstG bits (2^bits - N)

-- **The `show`-based defeq route does not scale — and the fix is not more heartbeats.**
--   This row first went through as a `show`, which forces `elabAt` to whnf through both gadget
--   bodies at once: it needed **4,000,000** heartbeats where `maAddConst` — three statements, one
--   fuel step below — fits in the default 200k.  1M was not enough.
-- `FormalRV.QParam.elab_call_idM` (`FormalRV/QParam/Elab.lean`) takes the lookup as an explicit
--   hypothesis and rewrites one call, leaving the callee unevaluated.  Same statement, same
--   `[propext, Classical.choice, Quot.sound]`, at the **default 200k** — a 20× reduction, measured
--   both ways before this was written down.  `d` is inferred: `rfl` reduces `find` and assigns it,
--   so no `GadgetDef` has to be transcribed after all — the objection that kept me off this route
--   was simply wrong.
-- This matters beyond one row: `maModAddConst` runs through 4-statement bodies at fuel 24–26,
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

`maCondAdd` is `maAddConst`'s shape with the masked preparation, so it is the same two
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

/-- the action of the masked wrapper is `conditionalAddConstGate`'s. -/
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
  -- `rfl` alone fails here and so does `simp [Circ.substE]`: the elaborated index carries a
  --   `0 + _` that `rfl` will not see through at reducible transparency.  Stripping the `some`
  --   first is what lets defeq finish — the same idiom `maPrepConstCell_lower` needed.
  exact congrArg some (by simp only [Nat.zero_add]; rfl)

/-- **And it is the library flag-copy.**  `copyTargetHighBitToFlag bits flagIdx` is
`Gate.CX (target_idx bits) flagIdx` (`Def.lean`), and `target_idx bits = 3*bits + 1` — so this
one is a `rfl`, not a bridge. -/
theorem maCopyFlagG_eq (bits flag : Nat) :
    maCopyFlagG bits flag = copyTargetHighBitToFlag bits flag := rfl

/-! ## §7 The two four-statement bodies — `maModAddDirty` and `maFlagUncompute`

A four-statement body parses `s₁ ⨾ (s₂ ⨾ (s₃ ⨾ s₄))`, so from an outer `G` the call costs 1 and
the three `.seq`s cost one each down the spine: `s₁` at `G-2`, `s₂` at `G-3`, `s₃` and `s₄` at
`G-4`.  With `maSubConst` needing 21 at `G-3`, `G = 24` serves every position.

This is where the `show` route would have died — 24 fuel steps through four nested gadget
bodies.  On `elab_call_idM` each row is one `rw` and three `toBaseCom_seq`s, at default
heartbeats. -/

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

/-- **And it is `modAddConstGate_dirtyFlag`.**  `Def.lean` is the same right-nested spine —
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

/-- **And it is `flagUncomputeGate`** (`Def.lean`), spine for spine. -/
theorem maFlagUncomputeG_applyNat (m cst flag : Nat) (f : BasisFn) :
    Gate.applyNat (maFlagUncomputeG (m+1) cst flag) f
      = Gate.applyNat (flagUncomputeGate (m+1) cst flag) f := by
  show Gate.applyNat (maAddConstG (m+2) cst)
        (Gate.applyNat (Gate.X flag)
          (Gate.applyNat (Gate.CX (3*(m+1) + 1) flag)
            (Gate.applyNat (maSubConstG (m+2) cst) f))) = _
  rw [maSubConstG_applyNat m cst f, maAddConstG_applyNat m cst _]
  rfl

/-! ## §8 `maModAddConst` — the row

Two statements, so `s₁` and `s₂` both sit at `G-2`; `G = 26` serves the 24 each needs.  The flag
index the `.prog` writes is `3*bits + 5`, and the library picks `adder_n_qubits (bits + 1)` — the
`_eq` below is the pin that those are the same wire, by `rfl`. -/

def maModAddConstG (bits N cst : Nat) : Gate :=
  Gate.seq (maModAddDirtyG bits N cst (3*bits + 5))
    (maFlagUncomputeG bits cst (3*bits + 5))

/-- The flag wire is the same wire — the `.prog` says `3*bits + 5`, the library says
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

/-- **The parse of `maModAddConst` has `modAddConstGate`'S action.**
`modAddConstGate bits N c = dirtyFlag ⨾ flagUncompute` at flag `adder_n_qubits (bits+1)`
(`Def.lean`), which `ma_flag_idx_eq` identifies with the `.prog`'s `3*bits + 5`. -/
theorem maModAddConstG_applyNat (m N cst : Nat) (f : BasisFn) :
    Gate.applyNat (maModAddConstG (m+1) N cst) f
      = Gate.applyNat (modAddConstGate (m+1) N cst) f := by
  show Gate.applyNat (maFlagUncomputeG (m+1) cst (3*(m+1) + 5))
        (Gate.applyNat (maModAddDirtyG (m+1) N cst (3*(m+1) + 5)) f) = _
  rw [maModAddDirtyG_applyNat m N cst _ f, maFlagUncomputeG_applyNat m cst _ _]
  rfl

/-! ## §9 `Gate.WellTyped` for the whole chain — §12b″ does the two preparations for free

The library `WellTyped` lemmas do **not** transfer.  `FormalRV/Arithmetic/Correctness.lean` proves
`Gate.WellTyped (adder_n_qubits (bits+1) + 1) (modAddConstGate bits N c)` — but that is about the
library term, and `maModAddConstG` is only its equal at the action level (`gidAdderG` re-associates
the adder and is uniform at 0/1).  `WellTyped` is a statement about the tree, so it must be built
for the tree the `.prog` actually parses to.  Reuse stops exactly where term-equality stops.

But §12b″'s `ascGate_wellTyped` covers both preparations at once, via the `_eq_ascGate` bridges
of §2 — one `omega` per cell instead of two inductions. -/

theorem maPrepConst_wt (dim bits cst : Nat) (h : 3*bits ≤ dim) (h0 : 0 < dim) :
    Gate.WellTyped dim (prepareConstRead bits cst) := by
  rw [prepareConstRead_eq_ascGate cst bits]
  refine ascGate_wellTyped (maPrepConstCellG cst) h0 bits (fun k hk => ?_)
  unfold maPrepConstCellG
  by_cases hb : Nat.testBit cst k
  · rw [ite_eq_left hb]; show 3*k < dim; omega
  · rw [ite_eq_right hb]; show (0:Nat) < dim; omega

theorem maPrepMasked_wt (dim bits N flag : Nat) (h : 3*bits ≤ dim) (hf : flag < dim)
    (hne : ∀ i, i < bits → flag ≠ 3*i) :
    Gate.WellTyped dim (prepareMaskedConstRead bits N flag) := by
  rw [prepareMaskedConstRead_eq_ascGate N flag bits]
  refine ascGate_wellTyped (maPrepMaskedCellG N flag) (by omega) bits (fun k hk => ?_)
  unfold maPrepMaskedCellG
  by_cases hb : Nat.testBit N k
  · rw [ite_eq_left hb]; exact ⟨hf, by omega, hne k hk⟩
  · rw [ite_eq_right hb]; show (0:Nat) < dim; omega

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

/-- the whole row's tree, WellTyped at the `dim` its `requires` names.
The flag sits at `3*bits + 5`, above the register (whose top wire is `3*bits + 4`), which is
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

/-! ## §10 The row's bands, and the pins of the parse

The three strided bands are the Gidney bands at `n = bits + 1`, spelled with `bits`:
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

/-- The pin.  If the parser builds a different term than this, the row below is about a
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

`wires_strided_q` returns `strideWires a st ((b - a + st - 1) / st)`, so each count arrives as a
division that `omega` must close to `bits + 1` — the `congr 1; omega` tail is that step. -/

theorem wires_ma_read (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c maReadBand = strideWires 0 3 (bits + 1) := by
  rw [wires_strided_q de F c _ _ _ 0 (3*bits + 3) 3 (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ (3*bits) 3
          (evalF_mul_nat _ _ _ _ _ 3 bits (evalF_lit_any _ _ _ _) hb) (evalF_lit_any _ _ _ _))
        (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_ma_target (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c maTargetBand = strideWires 1 3 (bits + 1) := by
  rw [wires_strided_q de F c _ _ _ 1 (3*bits + 4) 3 (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ (3*bits) 4
          (evalF_mul_nat _ _ _ _ _ 3 bits (evalF_lit_any _ _ _ _) hb) (evalF_lit_any _ _ _ _))
        (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_ma_carry (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c maCarryBand = strideWires 2 3 (bits + 1) := by
  rw [wires_strided_q de F c _ _ _ 2 (3*bits + 5) 3 (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ (3*bits) 5
          (evalF_mul_nat _ _ _ _ _ 3 bits (evalF_lit_any _ _ _ _) hb) (evalF_lit_any _ _ _ _))
        (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_ma_flag (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c maFlagBand = [3*bits + 5] :=
  wires_one_q de F c _ (3*bits + 5)
    (evalF_add_nat _ _ _ _ _ (3*bits) 5
      (evalF_mul_nat _ _ _ _ _ 3 bits (evalF_lit_any _ _ _ _) hb) (evalF_lit_any _ _ _ _))

/-! ## §11 The encoding bridge — obligation (A), and §11b earns its keep

The corpus writes four factors; `adder_input_F` is one function.  §11b peels the flag first —
the three register bands top out at wire `3*bits + 2`, so nothing they write can reach `3*bits + 5`
— and what is left is the three-band shape `gidAdder_basisOf` already has.

It is not literally `gidAdder_basisOf`.  That one writes `ketE (.var "a")` on the read band; this
row writes `ketConst false` there, because the modular adder starts from a zeroed read register.
`basisOf` sends those down different arms — a `foldl setAt` versus a `writeBits` — so they are not
definitionally equal even though both denote all-zero.  The read case below is a `foldl` case. -/

/-- **The register, alone** — the three strided bands, without any ancilla factor.

Extracted so that `maModAddConst` and `maCtrlModAddConst` share it.  Both rows tensor extra
one-wire factors on top of this same register; keeping the case analysis here means the tiling
argument is written once.  §11b then peels whatever each row adds. -/
theorem maRegister_basisOf (de : DefEnv) (F : Nat) (c : Ctx) (bits x : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ))
    (hx : SExpr.evalF de F c (SExpr.var "x") = (x : ℂ)) :
    basisOf de F c
        (Writer.tensor (Writer.tensor
          (Writer.ketConst false maReadBand)
          (Writer.ketE (.var "x") maTargetBand))
          (Writer.ketConst false maCarryBand)) (fun _ => false)
      = adder_input_F (bits + 1) 0 x := by
  -- The three register bands, outermost first: carry, then target, then read.
  simp only [basisOf, wires_ma_read de F c bits hb, wires_ma_target de F c bits hb,
             wires_ma_carry de F c bits hb, valN_toN hx]
  funext w
  by_cases hc : w ∈ strideWires 2 3 (bits + 1)
  · rw [foldl_setAtBit_mem false _ _ w hc]
    obtain ⟨j, hj, rfl⟩ := (mem_strideWires 2 3 (bits+1) w).mp hc
    show false = adder_input_F (bits+1) 0 x (2 + 3 * j)
    show false = (match (2 + 3*j) % 3 with | 0 => _ | 1 => _ | _ => false)
    rw [show (2 + 3 * j) % 3 = 2 by omega]
    rfl
  · rw [foldl_setAtC_notMem false _ _ w (fun q hq hqw => hc (hqw ▸ hq))]
    by_cases ht : w ∈ strideWires 1 3 (bits + 1)
    · obtain ⟨j, hj, rfl⟩ := (mem_strideWires 1 3 (bits+1) w).mp ht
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
          (fun i hi hiw => ht ((mem_strideWires 1 3 (bits+1) w).mpr ⟨i, hi, hiw⟩))]
      by_cases hr : w ∈ strideWires 0 3 (bits + 1)
      · rw [foldl_setAtBit_mem false _ _ w hr]
        obtain ⟨j, hj, rfl⟩ := (mem_strideWires 0 3 (bits+1) w).mp hr
        show false = adder_input_F (bits+1) 0 x (0 + 3 * j)
        show _ = (match (0 + 3*j) % 3 with
                  | 0 => decide ((0+3*j)/3 < bits+1) && Nat.testBit 0 ((0+3*j)/3)
                  | 1 => decide ((0+3*j)/3 < bits+1) && Nat.testBit x ((0+3*j)/3)
                  | _ => false)
        rw [show (0 + 3 * j) % 3 = 0 by omega, show (0 + 3 * j) / 3 = j by omega,
            decide_eq_true hj]
        -- the read register is zero, so this arm is `testBit 0 j`, not a variable's bit.
        simp
      · rw [foldl_setAtC_notMem false _ _ w (fun q hq hqw => hr (hqw ▸ hq))]
        -- Off every band: the three tile `[0, 3*(bits+1))`, so `w` is at or above it.
        show false = adder_input_F (bits+1) 0 x w
        have hw : ¬ (w / 3 < bits + 1) := by
          intro hlt
          have h3 : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
          rcases h3 with h | h | h
          · exact hr ((mem_strideWires 0 3 (bits+1) w).mpr ⟨w / 3, hlt, by omega⟩)
          · exact ht ((mem_strideWires 1 3 (bits+1) w).mpr ⟨w / 3, hlt, by omega⟩)
          · exact hc ((mem_strideWires 2 3 (bits+1) w).mpr ⟨w / 3, hlt, by omega⟩)
        show _ = (match w % 3 with
                  | 0 => decide (w/3 < bits+1) && Nat.testBit 0 (w/3)
                  | 1 => decide (w/3 < bits+1) && Nat.testBit x (w/3)
                  | _ => false)
        -- `simp [decide_eq_false hw]` over-reaches here: it rewrites past the `&&` and leaves
        --   `w / 3 ≤ bits → x.testBit (w / 3) = false`, a goal that is not even true in general.
        --   Killing the `decide` and stopping is the whole step.
        rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with h | h | h
        · rw [h, decide_eq_false hw]; rfl
        · rw [h, decide_eq_false hw]; rfl
        · rw [h]; rfl

/-- **The encoding is `false` above the register.**  Every wire at or past `3*(bits+1)` reads
    `false`, which is what lets §11b peel any ancilla factor a row tensors on.  Stated on
    `adder_input_F` — the `basisOf` form is one rewrite away and both are used below. -/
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
  · rw [h]; rfl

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

/-- the four-band writer of `maModAddConst` — the register plus its clean flag. -/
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
  -- §11b peels the flag in one line now that `maRegister_false_above` exists — this proof was
  --   twenty lines of `foldl`/`writeBits` bookkeeping before the register lemma was extracted.
  rw [basisOf_tensor_ketConst_of_agrees de F c _ false maFlagBand _ (fun w hw => by
        rw [wires_ma_flag de F c bits hb] at hw
        have : w = 3*bits + 5 := by simpa using hw
        subst this
        exact maRegister_false_above de F c bits x _ hb hx (by omega))]
  exact maRegister_basisOf de F c bits x hb hx

/-! ## §12 The row — `maModAddConst` meets its spec

The four obligations of `TRANSPLANT.md`, in order: the circuit is §4–§8 (`maModAddConst_lower`),
the semantics is free through §12, the assumes is §11's bridge, and the ensures is
`modAddConstGate_state_eq` read off per cell. -/

theorem maModAddConst_binders : maModAddConstReq.binders = [("x", some (SExpr.var "N"))] := rfl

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
  -- The old theorem, in one line — a full state equality (`modAddConstGate_state_eq` in
  -- `FormalRV/Arithmetic/ModularAdder/Gidney/ForwardFaithfulness/ConditionalAddStateEq.lean`)
  have hstate : Gate.applyNat (maModAddConstG bits N cst) (adder_input_F (bits+1) 0 jx)
      = adder_input_F (bits+1) 0 ((jx + cst) % N) := by
    obtain ⟨m, rfl⟩ : ∃ m, bits = m + 1 := ⟨bits - 1, by omega⟩
    rw [maModAddConstG_applyNat m N cst (adder_input_F (m+1+1) 0 jx)]
    exact modAddConstGate_state_eq (m+1) N cst jx hb1 hNpos hNle hjxN hcpos hclt
  have hV : toN (SExpr.evalF maDefs F cx
      (SExpr.mod (SExpr.add (.var "x") (.var "cst")) (.var "N"))) = (jx + cst) % N :=
    valN_toN (valN_mod _ _ _ _ _ (jx + cst) N (evalF_add_nat _ _ _ _ _ jx cst hxx hcx') hNx hNpos)
  refine ⟨?_, ?_⟩
  · -- (A) the encoding bridge — §11
    simp only [henc]
    exact maModAddConst_basisOf maDefs F cx bits jx hbx hxx
  · -- (B) the old theorem, per cell, over four bands
    intro p hp
    -- `simp only [henc]` on the goal, not just `hp`: §12c hands `enc` over as an unreduced
    --   beta-redex `(fun c' => …) cx`, and `rw` matches syntactically so it would miss it.
    simp only [henc]
    simp only [writerCells, wires_ma_read maDefs F cx bits hbx,
               wires_ma_target maDefs F cx bits hbx, wires_ma_carry maDefs F cx bits hbx,
               wires_ma_flag maDefs F cx bits hbx, hV, List.mem_append, List.mem_map] at hp
    -- Every band goes through `zipIdx` — `writerCells`' `ketConst` arm is
    --   `(wires).zipIdx.map (fun p => (p.1, bit))`, not a plain `map`.  `mem_strideWires`
    --   does not apply to any of the four; `stride_zipIdx_mem` applies to all of them.
    rcases hp with ((hp | hp) | hp) | hp
    · -- Read — cleared, and it started at 0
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
    · -- Target — the modular sum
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
    · -- Carry — cleared
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 2 3 (bits+1) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hstate]
      show adder_input_F (bits+1) 0 ((jx + cst) % N) (2 + 3*q.2) = false
      show (match (2 + 3*q.2) % 3 with | 0 => _ | 1 => _ | _ => false) = false
      rw [show (2 + 3*q.2) % 3 = 2 by omega]
      rfl
    · -- Flag — the borrowed ancilla, returned clean.  this is exactly the conjunct the wrapper
      --   `modAddConst_correct` does not state; only the state equality gives it.
      obtain ⟨q, hq, rfl⟩ := hp
      have hq1 : q.1 = 3*bits + 5 := by
        have h := List.mem_singleton.mp (by simpa using hq)
        rw [h]
      refine ⟨by simp only [hq1]; omega, ?_⟩
      simp only [hq1, hstate]
      show adder_input_F (bits+1) 0 ((jx + cst) % N) (3*bits + 5) = false
      show (match (3*bits + 5) % 3 with | 0 => _ | 1 => _ | _ => false) = false
      rw [show (3*bits + 5) % 3 = 2 by omega]
      rfl

/-! ### the capstone — the parse, not a hand-written `Circ`, meets the spec -/

/-- **The row, bound to the file.**  `C` is whatever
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

/-- Anti-vacuity.  `bits = 1`, `N = 2`, `cst = 1`, `dim = 9` satisfies every side condition —
`1 ≤ 1`, `0 < 2`, `2 ≤ 2^1`, `0 < 1`, `1 < 2`, `3*1 + 6 ≤ 9` — so the hypothesis stack above is
inhabited and the row is not passing on an impossible premise. -/
theorem maModAddConst_row_is_satisfiable (F : Nat) (c : Ctx)
    (hbc : c.lookupVar "bits" = ((1 : Nat) : ℂ))
    (hNc : c.lookupVar "N" = ((2 : Nat) : ℂ))
    (hcc : c.lookupVar "cst" = ((1 : Nat) : ℂ)) :
    specTriple maModAddConstReq maDefs F c 9 (gateCom 9 (maModAddConstG 1 2 1)) :=
  maModAddConst_meets_its_spec F c 9 1 2 1 hbc hNc hcc (by omega) (by omega) (by norm_num)
    (by omega) (by omega) (by omega) _ (maModAddConst_lower 9 1 2 1 _ _)

end FormalRV.QParamSpec.CorpusArithModularAdder
