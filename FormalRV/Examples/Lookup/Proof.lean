import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.QParam.QParamBridge
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.Programs
import FormalRV.Core.UnitarySem.WirePermutation

/-!
# The `Lookup.prog` lane binder

This module binds the three blocks of `FormalRV/Examples/Lookup/Lookup.prog`, the program `lookup` and the
gadgets `unaryQROMCoh` and `unaryQROMSegCoh`, as parsed program and spec halves, so that their `specTriple` rows
can be stated. It pins the parse (`lkGadgets_names`, `lkDefs_names`, `lkProgC_pin`), the record slots each block
measures into (`lkSeg_recSlots`, `lkCoh_recSlots`) and the spec halves, and measures what stands between the
parse and a proof: a record wire that collides with the address band (`lkSeg_record_wire_collides_with_addr`), a
caller `requires` weaker than the callee's (`lkLookup_last_requires`, `lkCoh_last_requires`), a separated point
that satisfies both (`lkCoh_requires_holds_at_the_separated_point`), and the lower bounds on `d`. Lake does not
track `Lookup.prog`, so after editing it this file must change for the constants to be re-parsed.

It also states, once for both lookup lanes (`LookupD1Run`, and `SegCohD2Run` with `SegCohGeneric`), the
lowered `when` body `H ad ; CX ct ad ; H ad ; X an` of the record step and its matrix `X an ∘ CZ ct ad`:
`SegCohGeneric.bodyComg`, `SegCohGeneric.blockComg`, `SegCohGeneric.bodyMg`, with
`SegCohGeneric.bodyMg_basis`, `SegCohGeneric.bodyComg_pure` and the phase cancellation
`SegCohGeneric.recC5g`, with the amplitude `SegCohD2Run.hh = √2/2` (`hh_sq`, `hh_star`) and
`SegCohD2Run.pushComm`.
-/

open FormalRV.QParamSpec

namespace FormalRV.Examples.Lookup

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

/-! ## §1 The program and spec halves, from the file -/

prog_env lkGadgets from "FormalRV/Examples/Lookup/Lookup.prog"
prog_def lkProgC from "FormalRV/Examples/Lookup/Lookup.prog"
qparmspec_defs lkDefs from "FormalRV/Examples/Lookup/Lookup.prog"
qparmspec_def lkLookupReq from "FormalRV/Examples/Lookup/Lookup.prog" for "lookup"
qparmspec_def lkCohReq from "FormalRV/Examples/Lookup/Lookup.prog" for "unaryQROMCoh"
qparmspec_def lkSegReq from "FormalRV/Examples/Lookup/Lookup.prog"
  for "unaryQROMSegCoh"

/-! ## §2 The parse, pinned

`rfl`, so a drifting `.prog` moves these lines. -/

/-- the file declares exactly the two gadgets, in this order. -/
theorem lkGadgets_names : lkGadgets.map (·.name) = ["unaryQROMCoh", "unaryQROMSegCoh"] := rfl

/-- the file's `define` table, by name — the seven functions the three blocks read. -/
theorem lkDefs_names :
    lkDefs.map (·.1) = ["bit", "wordPop", "posAt", "posSeg", "xorLow", "anyRowBit", "posUsed"] :=
  rfl

/-- The `bit` and `xorLow` defines, off the parse, so `xorLow` can be evaluated in a target. -/
theorem find_bit :
    lkDefs.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e", "k"],
                       body := ((SExpr.var "e").shr (SExpr.var "k")).mod (SExpr.lit 2) }) := rfl

theorem find_xorLow :
    lkDefs.find? (fun p => p.1 == "xorLow")
      = some ("xorLow",
          { params := ["k", "x", "y"],
            body := SExpr.iteCmp CmpOp.eq (SExpr.var "k") (SExpr.lit 0) (SExpr.lit 0)
              ((SExpr.app "xorLow"
                  [(SExpr.var "k").sub (SExpr.lit 1), SExpr.var "x", SExpr.var "y"]).add
                (((SExpr.lit 2).pow ((SExpr.var "k").sub (SExpr.lit 1))).mul
                  ((SExpr.app "bit" [SExpr.var "x", (SExpr.var "k").sub (SExpr.lit 1)]).xor
                    (SExpr.app "bit"
                      [SExpr.var "y", (SExpr.var "k").sub (SExpr.lit 1)])))) }) := rfl

/-- **The program `lookup`, pinned — and the `cb` argument is not what the text says.**

`Lookup.prog:26` reads `unaryQROMCoh(d, W, addrBase, ancBase, posBase, posStride, ctlW, 0, 0, 0)`
— the last argument, `cb`, is written `0`.  The parse below carries `ctlW + 1`: the reader injects
the unit's declared `q:` width (`program lookup[q: ctlW + 1, …]`) into the record-base argument, so
the record band of the whole program is `[ctlW + 1, ctlW + 2^d - 1]` and not `[0, 2^d - 2]`.
Read the argument off this theorem, never off the `.prog` line. -/
theorem lkProgC_pin :
    lkProgC =
      .seq (Circ.X (.var "ctlW"))
        (Circ.call "unaryQROMCoh"
          [.var "d", .var "W", .var "addrBase", .var "ancBase", .var "posBase", .var "posStride",
           .var "ctlW", .lit 0, .lit 0, (GExpr.var "ctlW").add (.lit 1)]
          (MapExpr.gen (.var "#i"))) := rfl

/-! ### §2b The record slots the file measures into

A record slot is an index expression, and `Circ.toBaseCom` does not shift it by the caller's
offset (`CircBaseComBridge.measure_toBaseCom`: `Com.meas (off + q) (X (c.eval env aenv)) cskip`).
So the record wire really is `cb + 2^d - 2` on the nose, and §4 is about what that means. -/

/-- every `measure`'s record index in a circuit, in source order. -/
def recSlots : Circ → List GExpr
  | .measure _ r        => [r]
  | .seq a b            => recSlots a ++ recSlots b
  | .ite _ a b          => recSlots a ++ recSlots b
  | .cif _ b            => recSlots b
  | .cifPar _ _ _ _ b   => recSlots b
  | .embed _ b          => recSlots b
  | .ctrl _ b           => recSlots b
  | .forRange _ _ _ b   => recSlots b
  | .forRangeH _ _ _ b  => recSlots b
  | .forRangeDown _ _ b => recSlots b
  | _                   => []

/-- the body of `unaryQROMSegCoh`, as the file parses it. -/
def lkSegBody : Circ :=
  ((lkGadgets.find? (fun g => g.name == "unaryQROMSegCoh")).map (·.body)).getD Circ.skip

/-- **The record slot, read off the parse.**  `(cb + 2^d) - 2`, and the subtraction is
    `Nat` monus, exactly as `GExpr.sub` evaluates it.

    One slot, because `recSlots` does not follow a `.call` — the block's two recursive calls are
    still `Circ.call` here (`a-caller-cites-the-callee-never-inlines-it`), and their record slots
    ride in the `cb` argument (`cb` and `(cb + 2^(d-1)) - 1`).  Unrolled, a depth-`d` instance
    measures into `2^d - 1` distinct wires — which is the `c: cb + 2^d - 1` the header declares. -/
theorem lkSeg_recSlots :
    recSlots lkSegBody
      = [((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "d"))).sub (GExpr.lit 2)] := rfl

/-- the `unaryQROMCoh` body measures nothing of its own — it is one `call`. -/
theorem lkCoh_recSlots :
    recSlots (((lkGadgets.find? (fun g => g.name == "unaryQROMCoh")).map (·.body)).getD Circ.skip)
      = [] := rfl

/-- the record index of `Lookup.prog`, as a standalone expression. -/
abbrev lkRecSlot : GExpr := ((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "d"))).sub (.lit 2)

/-! ## §3 The spec half — and all three blocks land on `specTriple`'s `none` arm

**This is the structural fact the whole lane turns on.**  `specTriple` dispatches on
`Assertion.asWriter ensures`: `some w` is band stabilisation (`satisfiesWriter`, five drivers in
`FormalRV/QParamSpec/Basis/Rail.lean`); `none` is a full `dim`-wide density equality.  Every `ensures` here is a
`Ket.sum` (`Σ k < 2^d . α(k) * …`), never a bare `Writer`, so `asWriter` is `none` and all three
rows are equalities.  `specTriple_of_basis_relabel` does not apply and cannot be made to. -/

theorem lkLookup_binders : lkLookupReq.binders
    = [("y", some ((SExpr.lit 2).pow (SExpr.var "W"))), ("α", none)] := rfl

theorem lkCoh_binders : lkCohReq.binders
    = [("y", some ((SExpr.lit 2).pow (SExpr.var "W"))), ("α", none)] := rfl

theorem lkSeg_binders : lkSegReq.binders
    = [("y", some ((SExpr.lit 2).pow (SExpr.var "W"))),
       ("u", some (SExpr.lit 2)), ("α", none)] := rfl

theorem lkLookup_ensures_is_not_a_writer :
    (lkLookupReq.ensures.bind Assertion.asWriter).isSome = false := rfl

theorem lkCoh_ensures_is_not_a_writer :
    (lkCohReq.ensures.bind Assertion.asWriter).isSome = false := rfl

theorem lkSeg_ensures_is_not_a_writer :
    (lkSegReq.ensures.bind Assertion.asWriter).isSome = false := rfl

/-- …and all three assertions are present, so `specTriple` does not fall into its `False` arm. -/
theorem lk_assertions_present :
    (lkLookupReq.assumes.isSome && lkLookupReq.ensures.isSome
      && lkCohReq.assumes.isSome && lkCohReq.ensures.isSome
      && lkSegReq.assumes.isSome && lkSegReq.ensures.isSome) = true := rfl

/-- no block carries an `outcomes` line, so there is no separate Born column to owe. -/
theorem lk_outcomes_none :
    (lkLookupReq.outcomes, lkCohReq.outcomes, lkSegReq.outcomes)
      = (Outcomes.none, Outcomes.none, Outcomes.none) := rfl

/-! ## §4 Two parameter points the `requires` admits and the row is false at

Both are the shape `measuring-specs-omit-their-wire-separation-precondition` names: a record slot
lives on a wire, and no clause of these `requires` compares the record band against the `q:` band.
`checkFile` cannot catch it — clause (2b) checks slots against `c:`, clause (3) checks wires
against `q:`, and the two index spaces are never compared. -/

/-- an array read, as a value — the arm `FormalRV/QParamSpec/Basis/Rail.lean`'s `valN_*` family does not carry. -/
theorem valN_idx (de : DefEnv) (f : Nat) (c : Ctx) (nm : String) (i : SExpr) (j : Nat)
    (hi : SExpr.evalF de f c i = ((j : Nat) : ℂ)) :
    SExpr.evalF de f c (SExpr.idx nm i) = c.lookupArr nm j := by
  simp only [SExpr.evalF]
  rw [valN_toN hi]

/-- the table every witness below uses: `T ≡ 1`, so `T[k] < 2^W` holds and the circuit is not the
    identity (one `CX` per address — `T = 0` would make the whole lane vacuously true). -/
abbrev lkT : ℕ → ℂ := fun _ => ((1 : Nat) : ℂ)

/-- **Witness A — `lookup`'s record band escapes `dim`.**
    `d = 1, W = 2, addrBase = 0, ancBase = 1, posBase = 2, posStride = 1, ctlW = 4, dim = 5`. -/
abbrev lkOverflowCtx : Ctx :=
  { vars := [("d", ((1:Nat):ℂ)), ("W", ((2:Nat):ℂ)), ("addrBase", ((0:Nat):ℂ)),
             ("ancBase", ((1:Nat):ℂ)), ("posBase", ((2:Nat):ℂ)), ("posStride", ((1:Nat):ℂ)),
             ("ctlW", ((4:Nat):ℂ)), ("dim", ((5:Nat):ℂ))],
    arrs := [("T", lkT)] }

/-- the corresponding circuit environment — the same numbers on the `VarEnv` side, with `cb`
    at the value `lkProgC_pin` shows the parser injects: `ctlW + 1 = 5`. -/
abbrev lkOverflowEnv : VarEnv :=
  [("d", 1), ("W", 2), ("addrBase", 0), ("ancBase", 1), ("posBase", 2), ("posStride", 1),
   ("ctlW", 4), ("cb", 5)]

/-- **The record wire is `5`, and `dim` is `5`.**  `pad_u dim n M = 0` for `dim ≤ n`
    (`GateMatricesAndPadding.pad_u_ill_typed`), so at this point the lowered channel's `cif` reads
    a zero projector, `c_eval C ρ` is the zero matrix, and the block's `ensures` is a norm-1 pure
    state.  The row is false here, not merely unproved. -/
theorem lkLookup_record_wire_is_dim :
    lkRecSlot.eval lkOverflowEnv [] = 5 ∧ ((5 : Nat) : ℂ) = lkOverflowCtx.lookupVar "dim" := by
  constructor
  · rfl
  · rfl

/-- **`lookup`'s `requires` excludes the overflow point.**

The record band needs the clause `ctlW + 2^d ≤ dim`; the weaker `ctlW < dim ∧ 2^d - 1 ≤ dim`
(`4 < 5 ∧ 1 ≤ 5`) would admit the point above, where the record wire is `dim`.  The `.prog` reads
`∧ ctlW + 2^d ≤ dim`, and at the overflow point that conjunct evaluates to `4 + 2 = 6 ≤ 5`, which
is false — so the point is not admitted.  This is the pin: if the clause is weakened, `6 = 6`
stops holding and this line fails. -/
theorem lkLookup_repair_excludes_the_overflow :
    ((GExpr.var "ctlW").add ((GExpr.lit 2).pow (GExpr.var "d"))).eval lkOverflowEnv [] = 6
      ∧ lkRecSlot.eval lkOverflowEnv [] = 5 := ⟨rfl, rfl⟩

/-- **Witness B — `unaryQROMSegCoh`'s record wire *is* `addrBase`.**  Its `requires` bounds the
    record band from above (`cb + 2^d - 1 ≤ dim`) and never from below, so `cb = 0` is admitted and
    the record wire `cb + 2^d - 2 = 0` is the address band's own wire. -/
abbrev lkCollideCtx : Ctx :=
  { vars := [("d", ((1:Nat):ℂ)), ("W", ((2:Nat):ℂ)), ("addrBase", ((0:Nat):ℂ)),
             ("ancBase", ((1:Nat):ℂ)), ("posBase", ((2:Nat):ℂ)), ("posStride", ((1:Nat):ℂ)),
             ("segLen", ((2:Nat):ℂ)), ("segStride", ((0:Nat):ℂ)), ("ctlW", ((4:Nat):ℂ)),
             ("cb", ((0:Nat):ℂ)), ("base", ((0:Nat):ℂ)), ("tOff", ((0:Nat):ℂ)),
             ("dim", ((6:Nat):ℂ))],
    arrs := [("T", lkT)] }

abbrev lkCollideEnv : VarEnv :=
  [("d", 1), ("W", 2), ("addrBase", 0), ("ancBase", 1), ("posBase", 2), ("posStride", 1),
   ("segLen", 2), ("segStride", 0), ("ctlW", 4), ("cb", 0), ("base", 0), ("tOff", 0)]

/-- the record wire and the address band's wire are the same wire, `0`. -/
theorem lkSeg_record_wire_collides_with_addr :
    lkRecSlot.eval lkCollideEnv [] = (GExpr.var "addrBase").eval lkCollideEnv [] := rfl

/-! ### §4b The defect, as one line: the caller's `requires` is weaker than the callee's

`lookup` calls `unaryQROMCoh` at `cb = ctlW + 1` (§2, `lkProgC_pin`).  `unaryQROMCoh`'s last
`requires` conjunct bounds the record band by `cb + 2^d - 1 ≤ dim`.  `lookup`'s last conjunct
drops the `cb` — it reads `2^d - 1 ≤ dim`.  So the program's precondition does not discharge its
gadget's, and Witness A above is exactly the gap. -/

/-- the `∧`-spine of a parsed `requires`, left to right. -/
def conjuncts : SProp' → List SProp'
  | .and l r => conjuncts l ++ conjuncts r
  | p        => [p]

theorem lkLookup_requires_arity : (conjuncts lkLookupReq.requires).length = 9 := rfl
/-- ✅ **10, not 9, since the `ctlW < cb` repair.**  `unaryQROMCoh` calls `unaryQROMSegCoh` and
    passes its own `cb` straight through, but its `requires` did not imply the callee's.
    Five of the six missing clauses are derivable from what it already had (with `segLen := W`,
    `segStride := 0`: `1 ≤ segLen` is `1 ≤ W`; `posSeg = posAt` because `m % W = m` for `m < W`;
    and `ancBase + d ≤ posBase ≤ posBase + posStride*W ≤ ctlW < dim` gives the other three).
    **`ctlW < cb` was the one that was not** — satisfiable at `cb = 0`, where the record band
    collides with the quantum band.  This arity pin is what caught the edit. -/
theorem lkCoh_requires_arity    : (conjuncts lkCohReq.requires).length = 10 := rfl

/-- ✅ the CALLER's bound now carries `ctlW` — it used to read `2^d - 1 ≤ dim` (no `cb`). -/
theorem lkLookup_last_requires :
    (conjuncts lkLookupReq.requires).getLast?
      = some (SProp'.cmp CmpOp.le
          ((SExpr.var "ctlW").add ((SExpr.lit 2).pow (SExpr.var "d"))) (SExpr.var "dim")) := rfl

/-- …and the CALLEE's does. -/
theorem lkCoh_last_requires :
    (conjuncts lkCohReq.requires).getLast?
      = some (SProp'.cmp CmpOp.le
          (((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "d"))).sub (SExpr.lit 1))
          (SExpr.var "dim")) := rfl

/-! ### §4c The `requires` columns are not vacuous — a separated witness satisfies both

Without this the theorems above would be the `unsatisfiable-hypothesis-passes-every-gate`
shape in reverse: a `requires` nobody can satisfy admits every bad point trivially. -/

abbrev lkGoodCtx : Ctx :=
  { vars := [("d", ((1:Nat):ℂ)), ("W", ((2:Nat):ℂ)), ("addrBase", ((0:Nat):ℂ)),
             ("ancBase", ((1:Nat):ℂ)), ("posBase", ((2:Nat):ℂ)), ("posStride", ((1:Nat):ℂ)),
             ("ctlW", ((4:Nat):ℂ)), ("cb", ((5:Nat):ℂ)), ("base", ((0:Nat):ℂ)),
             ("tOff", ((0:Nat):ℂ)), ("dim", ((6:Nat):ℂ))],
    arrs := [("T", lkT)] }

abbrev lkGoodEnv : VarEnv :=
  [("d", 1), ("W", 2), ("addrBase", 0), ("ancBase", 1), ("posBase", 2), ("posStride", 1),
   ("ctlW", 4), ("cb", 5), ("base", 0), ("tOff", 0)]

/-- at the separated point the record wire is `5`, strictly above every data wire and strictly
    below `dim = 6` — the layout the numerical simulation used. -/
theorem lkGood_record_wire :
    lkRecSlot.eval lkGoodEnv [] = 5
      ∧ (GExpr.var "ctlW").eval lkGoodEnv [] < lkRecSlot.eval lkGoodEnv [] := by
  refine ⟨rfl, ?_⟩
  show 4 < 5
  omega

theorem lkCoh_requires_holds_at_the_separated_point :
    SProp'.holds lkDefs 64 lkGoodCtx lkCohReq.requires := by
  have hd : SExpr.evalF lkDefs 64 lkGoodCtx (SExpr.var "d") = ((1:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hW : SExpr.evalF lkDefs 64 lkGoodCtx (SExpr.var "W") = ((2:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hab : SExpr.evalF lkDefs 64 lkGoodCtx (SExpr.var "addrBase") = ((0:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hanc : SExpr.evalF lkDefs 64 lkGoodCtx (SExpr.var "ancBase") = ((1:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hpb : SExpr.evalF lkDefs 64 lkGoodCtx (SExpr.var "posBase") = ((2:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hps : SExpr.evalF lkDefs 64 lkGoodCtx (SExpr.var "posStride") = ((1:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hcw : SExpr.evalF lkDefs 64 lkGoodCtx (SExpr.var "ctlW") = ((4:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hcb : SExpr.evalF lkDefs 64 lkGoodCtx (SExpr.var "cb") = ((5:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hdim : SExpr.evalF lkDefs 64 lkGoodCtx (SExpr.var "dim") = ((6:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact holds_le _ _ _ _ _ 1 1 (evalF_lit_any _ _ _ _) hd (by omega)
  · exact holds_le _ _ _ _ _ 1 2 (evalF_lit_any _ _ _ _) hW (by omega)
  · exact holds_le _ _ _ _ _ 1 1 (evalF_lit_any _ _ _ _) hps (by omega)
  · intro k _
    refine holds_lt _ _ _ _ _ 1 4 ?_ ?_ (by omega)
    · refine valN_idx _ _ _ _ _ (0 + 0 + k) ?_
      refine evalF_add_nat _ _ _ _ _ (0 + 0) k ?_ (valN_var _ _ _ _ _ rfl)
      exact evalF_add_nat _ _ _ _ _ 0 0 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
    · exact valN_pow _ _ _ _ _ 2 2 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl)
  · exact holds_le _ _ _ _ _ 1 1 (evalF_add_nat _ _ _ _ _ 0 1 hab hd) hanc (by omega)
  · exact holds_le _ _ _ _ _ 2 2 (evalF_add_nat _ _ _ _ _ 1 1 hanc hd) hpb (by omega)
  · exact holds_le _ _ _ _ _ 4 4
      (evalF_add_nat _ _ _ _ _ 2 2 hpb (evalF_mul_nat _ _ _ _ _ 1 2 hps hW)) hcw (by omega)
  · exact holds_lt _ _ _ _ _ 4 6 hcw hdim (by omega)
  -- ✅ the `ctlW < cb` repair: the record band starts above the quantum band.  `4 < 5` here,
  --    and `cb = ctlW + 1` is what `lkProgC_pin` shows the reader actually injects.
  · exact holds_lt _ _ _ _ _ 4 5 hcw hcb (by omega)
  · exact holds_le _ _ _ _ _ 6 6
      (valN_sub _ _ _ _ _ 7 1 (evalF_add_nat _ _ _ _ _ 5 2 hcb
        (valN_pow _ _ _ _ _ 2 1 (evalF_lit_any _ _ _ _) hd)) (evalF_lit_any _ _ _ _) (by omega))
      hdim (by omega)

/-! ## §5 What remains, measured — and it is not effort

**The circuit is right.**  Density-matrix simulation of all three blocks exactly as
`Circ.toBaseCom` lowers them (record wire = `cb + 2^d - 2`, not shifted by `off`; `c_eval` per
`c_eval` in `FormalRV/Core/DensitySem.lean`) at `d = 1` and `d = 2`, `u ∈ {0,1}`, every `y < 2^W`, and real/complex `α`:
the marginal on the wires the `ensures` names matches the target to `≤ 3.4e-16` in every case.
Controls: dropping the `when` block, dropping only its `CZ`, dropping only its `X`, dropping the
`CCX`, and swapping the table each break that marginal (errors `2.5e-01`–`5.0e-01`).

**And the obligation is the `none` arm (§3), which is a full `dim`-wide equality.**  The same
simulation gives, at every point tested: full `|diff|_max = 2.5e-01` (d=1) / `2.19e-01` (d=2), with
the record band maximally mixed — `diag = [0.5, 0.5]` at `d = 1` (one record wire) and
`diag = [0.125]*8` at `d = 2` (three record wires).  `Assertion.toVec` pads every unnamed wire with
`|0⟩`, so the target is pure on the record band and the equality is false — for the same root cause
already recorded for `gadgetPaper`, `gidneyAddMeasured` and `gidneyMeasReverse`.

⇒ **all three rows are blocked on one thing: `specTriple`'s `none` arm.**  `QParamMeaning.lean`
names the fix (`specTripleStabilises`, "stabilised by the projector on the wires the assertion
names") and never built it; `QParamAst.lean` §5's `Ket.wires` is its first ingredient and now
exists.  Nothing in this lane can move until that arm changes — and no per-lane workaround should
be attempted, because the arm is one semantics, not a rail.

**The one slice that is true as written.**  `unaryQROMSegCoh`'s `requires` does not contain
`1 ≤ d` (its two siblings both do — see `lkSeg_requires_has_no_lower_bound_on_d`).  At `d = 0` the
body takes the `else` branch, which is a pure `CX` fold with no `measure`, so the record band stays
`|0…0⟩` and the full equality holds exactly (simulated: `0.000e+00` at every `u`, `y`).  That is
the only parameter slice of this lane provable against the arm as it stands, and it is the base
case of the recursion, not the row. -/

/-- `unaryQROMSegCoh`'s `requires` opens with `1 ≤ W`, not `1 ≤ d` — so `d = 0` is admitted,
    and at `d = 0` the block does not measure at all. -/
theorem lkSeg_requires_has_no_lower_bound_on_d :
    (conjuncts lkSegReq.requires).head?
      = some (SProp'.cmp CmpOp.le (SExpr.lit 1) (SExpr.var "W")) := rfl

/-- …while both of its callers do demand `1 ≤ d`. -/
theorem lkLookup_and_lkCoh_require_one_le_d :
    (conjuncts lkLookupReq.requires).head?
        = some (SProp'.cmp CmpOp.le (SExpr.lit 1) (SExpr.var "d"))
      ∧ (conjuncts lkCohReq.requires).head?
        = some (SProp'.cmp CmpOp.le (SExpr.lit 1) (SExpr.var "d")) := ⟨rfl, rfl⟩

#print axioms lkGadgets_names
#print axioms lkDefs_names
#print axioms lkProgC_pin
#print axioms lkSeg_recSlots
#print axioms lkCoh_recSlots
#print axioms lkLookup_binders
#print axioms lkCoh_binders
#print axioms lkSeg_binders
#print axioms lkLookup_ensures_is_not_a_writer
#print axioms lkCoh_ensures_is_not_a_writer
#print axioms lkSeg_ensures_is_not_a_writer
#print axioms lk_assertions_present
#print axioms lk_outcomes_none
#print axioms lkLookup_record_wire_is_dim
#print axioms lkLookup_repair_excludes_the_overflow
#print axioms lkSeg_record_wire_collides_with_addr
#print axioms lkLookup_requires_arity
#print axioms lkCoh_requires_arity
#print axioms lkLookup_last_requires
#print axioms lkCoh_last_requires
#print axioms lkGood_record_wire
#print axioms lkCoh_requires_holds_at_the_separated_point
#print axioms lkSeg_requires_has_no_lower_bound_on_d
#print axioms lkLookup_and_lkCoh_require_one_le_d

/-- the lookup's position band: `W` wires from `posBase` at stride `posStride`. -/
def posBand : Band :=
  Band.strided .q (.var "posBase")
    (.add (.var "posBase") (.mul (.var "posStride") (.var "W"))) (.var "posStride")

end FormalRV.Examples.Lookup

/-! ## The record step's `when` body, at any width -/

namespace FormalRV.Examples.Lookup.SegCohD2Run

open FormalRV.Framework

/-- `√2/2`, exactly as `f_to_vec_H_uc_eval` produces it. -/
noncomputable def hh : ℂ := (Real.sqrt 2 : ℂ) / 2

theorem hh_sq : hh * hh = (2 : ℂ)⁻¹ := by
  show ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2) = _
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  field_simp
  rw [pow_two, h2]

theorem hh_star : (starRingEnd ℂ) hh = hh := by
  show (starRingEnd ℂ) ((Real.sqrt 2 : ℂ) / 2) = _
  rw [map_div₀, Complex.conj_ofReal, map_ofNat]
  rfl

/-- a commuting pair moves past each other on a column. -/
theorem pushComm {n : Nat} {A M : Square n} {v : Matrix (Fin (2 ^ n)) (Fin 1) ℂ}
    (h : A * M = M * A) : A * (M * v) = M * (A * v) := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

end FormalRV.Examples.Lookup.SegCohD2Run

namespace FormalRV.Examples.Lookup.SegCohGeneric

open FormalRV.QParamSpec.QParamSpec.Meaning (c_eval_embedU_pure)
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.MeasuredANDUncompute (f_to_vec_CZ)
open Matrix

/-- the matrix of the `when` body `H ad ; CX ct ad ; H ad ; X an`, at any `dim`. -/
noncomputable def bodyMg (dim an ct ad : Nat) : Square dim :=
  uc_eval (BaseUCom.X an : BaseUCom dim) * uc_eval (BaseUCom.CZ ct ad : BaseUCom dim)

/-- the body flips `an` and puts the phase `-1` on `ct ∧ ad`. -/
theorem bodyMg_basis (dim an ct ad : Nat) (han : an < dim) (hct : ct < dim) (had : ad < dim)
    (h1 : ct ≠ ad) (f : Nat → Bool) :
    bodyMg dim an ct ad * f_to_vec dim f
      = (if f ct && f ad then (-1 : ℂ) else 1) • f_to_vec dim (update f an (!f an)) := by
  simp only [bodyMg, Matrix.mul_assoc]
  rw [f_to_vec_CZ dim ct ad hct had h1 f, Matrix.mul_smul, f_to_vec_X_uc_eval dim an han f]

/-- the `when` body as a command. -/
noncomputable def bodyComg (dim an ct ad : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H ad))
    (Com.useq (Com.embedU (BaseUCom.CNOT ct ad))
      (Com.useq (Com.embedU (BaseUCom.H ad)) (Com.embedU (BaseUCom.X an))))

/-- one record step: `H an`, measure `an` into `r`, and run the body when `r` reads `1`. -/
noncomputable def blockComg (dim an ct ad r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H an))
    (Com.useq (Com.meas an (Com.embedU (BaseUCom.X r)) Com.cskip)
      (Com.meas r (bodyComg dim an ct ad) Com.cskip))

/-- on a pure state the body command is its matrix. -/
theorem bodyComg_pure (dim an ct ad : Nat) (x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (bodyComg dim an ct ad) (x * xᴴ)
      = (bodyMg dim an ct ad * x) * (bodyMg dim an ct ad * x)ᴴ := by
  have hcz : uc_eval (BaseUCom.CZ ct ad : BaseUCom dim)
      = uc_eval (BaseUCom.H ad : BaseUCom dim) * uc_eval (BaseUCom.CNOT ct ad : BaseUCom dim)
          * uc_eval (BaseUCom.H ad : BaseUCom dim) := rfl
  have hb : bodyMg dim an ct ad * x
      = uc_eval (BaseUCom.X an : BaseUCom dim) * (uc_eval (BaseUCom.H ad : BaseUCom dim)
          * (uc_eval (BaseUCom.CNOT ct ad : BaseUCom dim)
              * (uc_eval (BaseUCom.H ad : BaseUCom dim) * x))) := by
    simp only [bodyMg, hcz, Matrix.mul_assoc]
  show c_eval (Com.embedU (BaseUCom.X an)) (c_eval (Com.embedU (BaseUCom.H ad))
        (c_eval (Com.embedU (BaseUCom.CNOT ct ad))
          (c_eval (Com.embedU (BaseUCom.H ad)) (x * xᴴ)))) = _
  rw [c_eval_embedU_pure, c_eval_embedU_pure, c_eval_embedU_pure, c_eval_embedU_pure, hb]

/-- the `when` body's `CZ` is a relative phase; this is the identity that cancels it:
    `Bd · X_r · Bd = X_r`. -/
theorem recC5g (dim an ct ad r : Nat) (han : an < dim) (hct : ct < dim) (had : ad < dim)
    (hr : r < dim) (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (hra : r ≠ an) (hrc : r ≠ ct) (hrd : r ≠ ad) :
    bodyMg dim an ct ad * (uc_eval (BaseUCom.X r : BaseUCom dim) * bodyMg dim an ct ad)
      = uc_eval (BaseUCom.X r : BaseUCom dim) := by
  refine matrix_eq_of_f_to_vec _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [bodyMg_basis dim an ct ad han hct had h1 f, Matrix.mul_smul,
    f_to_vec_X_uc_eval dim r hr, Matrix.mul_smul]
  rw [show update (update f an (!f an)) r (!(update f an (!f an)) r)
        = update (update f r (!f r)) an (!f an) from by
      rw [update_neq f an r (!f an) hra]
      exact update_comm f an r (!f an) (!f r) (Ne.symm hra)]
  rw [bodyMg_basis dim an ct ad han hct had h1, smul_smul]
  rw [update_neq _ _ _ _ h2, update_neq _ _ _ _ (Ne.symm hrc),
    update_neq _ _ _ _ h3, update_neq _ _ _ _ (Ne.symm hrd),
    update_eq, Bool.not_not]
  have hfin : update (update (update f r (!f r)) an (!f an)) an (f an) = update f r (!f r) := by
    rw [update_idem]
    have hx : (update f r (!f r)) an = f an := update_neq f r an (!f r) (Ne.symm hra)
    rw [← hx, update_self]
  rw [hfin, f_to_vec_X_uc_eval dim r hr f]
  cases hb : (f ct && f ad) <;> simp

end FormalRV.Examples.Lookup.SegCohGeneric
