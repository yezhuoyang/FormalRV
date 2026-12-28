import FormalRV.Arithmetic.Corpus.CorpusArithCuccaro
import FormalRV.Arithmetic.RippleCarryAdder.DecideWitnesses.FinalCXLayer
import FormalRV.Arithmetic.RippleCarryAdder.PropagationReverse.ApplyNatBridge
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.WellTypedBackbone
-- for `gidney_target_val_testBit`: the bitwise form the corpus's `ensures` cells need.
-- `gidney_adder_correct_full`'s target conjunct is a value (`gidney_target_val … = (a+b)%2^n`);
--   a row reads cells, so the value theorem alone is not enough.
import FormalRV.Arithmetic.Adder.Gidney

/-!
# Gidney's adder: the carry chain and the resource columns

The parsed file, the carry chain as a function and its equality with the library's carry, the
bands of the three registers, the row of the adder over its cascade, and the resource columns of
the leaves. `CorpusArithGidney` lowers the cells and the cascades and proves the adder's encoding.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CorpusArithGidney

open FormalRV.QParamSpec.Meaning
open FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.QParamSpec.BasisRail
open FormalRV.Arithmetic.Corpus
open FormalRV.Arithmetic

/-! ## §1 The file, as a parse -/

prog_env gidGadgets from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog"
qparmspec_defs gidDefs from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog"

qparmspec_def gidFinalCxReq from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidFinalCxCascade"
qparmspec_def gidAdderReq from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidAdder"

/-! ### §1b The four cascade rows, bound

Binding these four gadgets' specs with `qparmspec_def` turns each spec into a `Prop` a proof can
target; the ledger counts a `qparmspec_def`, not a parsed spec, as an obligation.

The lowerings for all four are in §6–§9 (`gidForwardProp_lower_G`, `gidForwardFull_lower_G`,
`gidPropRevPatched_lower_G`, `gidForwardFullRevPatched_lower_G`), with their `applyNat` bridges to
the library cascades and their `WellTyped` facts, so the circuit half of each row is discharged
there; the spec half of these four rows is not proved in this file. -/

qparmspec_def gidFwdPropReq from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidForwardProp"
qparmspec_def gidFwdFullReq from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidForwardFull"
qparmspec_def gidPropRevPReq from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidPropRevPatched"
qparmspec_def gidFullRevPReq from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidForwardFullRevPatched"

theorem gidFwdPropReq_present :
    (gidFwdPropReq.assumes.isSome && gidFwdPropReq.ensures.isSome) = true := rfl
theorem gidFwdFullReq_present :
    (gidFwdFullReq.assumes.isSome && gidFwdFullReq.ensures.isSome) = true := rfl
theorem gidPropRevPReq_present :
    (gidPropRevPReq.assumes.isSome && gidPropRevPReq.ensures.isSome) = true := rfl
theorem gidFullRevPReq_present :
    (gidFullRevPReq.assumes.isSome && gidFullRevPReq.ensures.isSome) = true := rfl

/-- the five new `define`s reached Lean.  Without this the `ensures` would name functions the
    `DefEnv` does not carry, and every value lemma below would be about `0`. -/
theorem gid_defs_carry_the_carry_chain :
    (gidDefs.map Prod.fst) = ["bit", "xorN", "andN", "maj3", "gCarry",
                              "gAWord", "gBWord", "gCWord", "gRevC"] := rfl

/-- the file declares the same `define bit` / `define xorN` as `Shor.prog`, so the generalised
    value chain serves it unchanged — no `gidDefs` copy is written.
    It sits above §1c because `gCarry_value_is_satisfiable` instantiates the `bit` lookup. -/
theorem gid_bit_lookup : gidDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem gid_xorN_lookup : gidDefs.find? (fun p => p.1 == "xorN")
    = some ("xorN", { params := ["k","x","y"], body := xorNBody }) := rfl

/-! ## §1c The carry chain as a value: from `gCarry` to the library `Adder.carry`

The `ensures` of the four cascade rows name `gCarry`, `gAWord`, `gBWord` and `gCWord`, which are
`define`s of the `.prog`, while the library invariants (`Gidney.post_last_bit_invariant`,
`Gidney.propagation_step_invariant`) are stated in `Adder.carry false j a.testBit b.testBit`. This
section proves that the two are the same function. It is stated for every `DefEnv` that declares the
`define`s, with the two `find?` lookups as hypotheses, as `BasisRail` §8a′ does for `xorN`. -/

/-! ### The model on natural numbers

The section uses `maj3N`, `carryAtN` and the eight-case lemma `maj3N_eq_majority` of
`CorpusArithCuccaroRail`. `carryAtN k a b 0` is the value of `gCarry k a b`:
`carryAt(k+1,u,v,cin) = maj3(carryAt(k,…), bit(v,k), bit(u,k))` is the recursion of `gCarry` with
`cin` as an argument instead of the constant `0`.

The `define` `gCarry` has three parameters where `carryAt` of `cuccaro.prog` has four, so its body,
lookup, unfolding and value lemma are proved below. -/

/-! **The carry chain of the `.prog` is the library carry.** `carryAtN k a b 0`, the value of
`gCarry`, is the 0/1 encoding of `Adder.carry false k a.testBit b.testBit`, the function in which
every `Gidney.*_invariant` is stated.

`carryAtN_eq_cuccaro_carry` (`Audit/Textbook/Semantic/Composition/Proof/ChainRows.lean`) relates the
same `carryAtN` to `cuccaro_carry`, the carry of the Cuccaro adder. -/
/-- `Boolean.majority` (an `||` of three conjunctions) and `Adder.carry`'s step (an `xor` of
    three conjunctions) are the same function on `Bool`.  Eight cases; `decide`.
    It is needed because `maj3N_eq_majority` is stated with `Boolean.majority` and `Adder.carry` is
    written in the `xor` form. -/
theorem gid_majority_is_the_carry_step (aa bb cc : Bool) :
    Boolean.majority cc bb aa = xor (xor (aa && bb) (bb && cc)) (aa && cc) := by
  cases aa <;> cases bb <;> cases cc <;> rfl

theorem carryAtN_eq_adder_carry (a b : Nat) : ∀ k : Nat,
    carryAtN k a b 0 = if Adder.carry false k (Nat.testBit a) (Nat.testBit b) then 1 else 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
      show maj3N (carryAtN m a b 0) (bitN b m) (bitN a m) = _
      rw [ih]
      show maj3N (if Adder.carry false m (Nat.testBit a) (Nat.testBit b) then 1 else 0)
             (if Nat.testBit b m then 1 else 0) (if Nat.testBit a m then 1 else 0) = _
      -- `Boolean.majority` is `(a&&b) || (a&&c) || (b&&c)` while the step of
      -- `Adder.carry` is `xor (xor (a&&b) (b&&c)) (a&&c)`. They are the same function and
      -- different terms, so `rfl` does not close the goal.
      rw [maj3N_eq_majority, gid_majority_is_the_carry_step]
      rfl

abbrev maj3Body : SExpr :=
  SExpr.xor (.var "w")
    (SExpr.mul (SExpr.xor (.var "u") (.var "w")) (SExpr.xor (.var "v") (.var "w")))

abbrev gCarryBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
    (SExpr.app "maj3"
      [SExpr.app "gCarry" [SExpr.sub (.var "k") (.lit 1), .var "a", .var "b"],
       SExpr.app "bit" [.var "b", SExpr.sub (.var "k") (.lit 1)],
       SExpr.app "bit" [.var "a", SExpr.sub (.var "k") (.lit 1)]])

/-- the two `define`s are these, in the corpus's own `DefEnv`.  `rfl`, so it is the parse. -/
theorem gid_maj3_lookup : gidDefs.find? (fun p => p.1 == "maj3")
    = some ("maj3", { params := ["u","v","w"], body := maj3Body }) := rfl

theorem gid_gCarry_lookup : gidDefs.find? (fun p => p.1 == "gCarry")
    = some ("gCarry", { params := ["k","a","b"], body := gCarryBody }) := rfl

theorem maj3_unfold_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "maj3")
      = some ("maj3", { params := ["u","v","w"], body := maj3Body }))
    (F : Nat) (c : Ctx) (U V W : SExpr) :
    SExpr.evalF de (F+1) c (SExpr.app "maj3" [U, V, W])
      = SExpr.evalF de F
          { c with vars := [("u", SExpr.evalF de F c U), ("v", SExpr.evalF de F c V),
                            ("w", SExpr.evalF de F c W)] ++ c.vars } maj3Body := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

theorem gCarry_unfold_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "gCarry")
      = some ("gCarry", { params := ["k","a","b"], body := gCarryBody }))
    (F : Nat) (c : Ctx) (K A B : SExpr) :
    SExpr.evalF de (F+1) c (SExpr.app "gCarry" [K, A, B])
      = SExpr.evalF de F
          { c with vars := [("k", SExpr.evalF de F c K), ("a", SExpr.evalF de F c A),
                            ("b", SExpr.evalF de F c B)] ++ c.vars } gCarryBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

theorem maj3_value_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "maj3")
      = some ("maj3", { params := ["u","v","w"], body := maj3Body }))
    (u v w : Nat) (F : Nat) (c : Ctx) (U V W : SExpr)
    (hU : SExpr.evalF de F c U = (u : ℂ))
    (hV : SExpr.evalF de F c V = (v : ℂ))
    (hW : SExpr.evalF de F c W = (w : ℂ)) :
    SExpr.evalF de (F+1) c (SExpr.app "maj3" [U, V, W]) = ((maj3N u v w : Nat) : ℂ) := by
  rw [maj3_unfold_gen de hlk F c U V W, hU, hV, hW]
  set c' : Ctx := { c with vars := [("u", (u:ℂ)), ("v", (v:ℂ)), ("w", (w:ℂ))] ++ c.vars } with hc'
  show SExpr.evalF de F c' (SExpr.xor _ _) = _
  refine valN_xor de F c' _ _ w ((Nat.xor u w) * (Nat.xor v w))
    (valN_var _ _ _ _ _ rfl) ?_
  exact evalF_mul_nat de F c' _ _ (Nat.xor u w) (Nat.xor v w)
    (valN_xor de F c' _ _ u w (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
    (valN_xor de F c' _ _ v w (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))

/-- **`gCarry` as a value — the fuel-bounded chain.**

**The fuel grows by *two* per level, not one.**  `xorN`'s recursive call sits directly in its
body, so entering costs 1 and its bound is `F + (k+1)`.  `gCarry`'s recursive call sits inside A
`maj3` argument, so a level costs one unit to enter `gCarry` and a second to enter `maj3` before
the recursion is reached — the shape `vCas` pays.  The bound is `F + 2*k + 1`, and at level `k`
the inner call lands at exactly `F + 2*(k-1) + 1`, which is the induction hypothesis.
Getting this wrong is silent: one unit short and the recursion bottoms out at the `k = 0` arm,
so the whole chain would read `0` and every row built on it would be a well-typed false claim. -/
theorem gCarry_value_gen (de : DefEnv)
    (hlkG : de.find? (fun p => p.1 == "gCarry")
      = some ("gCarry", { params := ["k","a","b"], body := gCarryBody }))
    (hlkM : de.find? (fun p => p.1 == "maj3")
      = some ("maj3", { params := ["u","v","w"], body := maj3Body }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (a b : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Ae Be : SExpr),
      (∀ f, SExpr.evalF de f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF de f c Ae = (a : ℂ)) →
      (∀ f, SExpr.evalF de f c Be = (b : ℂ)) →
      SExpr.evalF de (F + 2*k + 1) c (SExpr.app "gCarry" [Ke, Ae, Be])
        = ((carryAtN k a b 0 : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke Ae Be hK hA hB
      have hf : F + 2*0 + 1 = F + 1 := by omega
      rw [hf, gCarry_unfold_gen de hlkG F c Ke Ae Be, hK F, hA F, hB F]
      set c' : Ctx := { c with vars := [("k", ((0:Nat):ℂ)), ("a", ((a:Nat):ℂ)),
                                        ("b", ((b:Nat):ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq de F c' _ _ _ _ 0 0 (carryAtN 0 a b 0)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) (fun _ => ?_) (fun h => absurd rfl h)
      show SExpr.evalF de F c' (SExpr.lit 0) = _
      rw [evalF_lit_any]; rfl
  | succ m ih =>
      intro F c Ke Ae Be hK hA hB
      have hf : F + 2*(m+1) + 1 = (F + 2*m + 2) + 1 := by omega
      rw [hf, gCarry_unfold_gen de hlkG (F + 2*m + 2) c Ke Ae Be,
          hK (F + 2*m + 2), hA (F + 2*m + 2), hB (F + 2*m + 2)]
      set c' : Ctx := { c with vars := [("k", (((m+1):Nat):ℂ)), ("a", ((a:Nat):ℂ)),
                                        ("b", ((b:Nat):ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq de (F + 2*m + 2) c' _ _ _ _ (m+1) 0 (carryAtN (m+1) a b 0)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) (fun h => absurd h (by omega))
        (fun _ => ?_)
      have hfm : F + 2*m + 2 = (F + 2*m + 1) + 1 := by omega
      rw [hfm]
      show SExpr.evalF de ((F + 2*m + 1) + 1) c' (SExpr.app "maj3" [_, _, _]) = _
      have hsub : ∀ f, SExpr.evalF de f c' (SExpr.sub (.var "k") (.lit 1)) = ((m : Nat) : ℂ) := by
        intro f
        have := valN_sub de f c' (.var "k") (.lit 1) (m+1) 1
          (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _)
        simpa using this
      refine maj3_value_gen de hlkM (carryAtN m a b 0) (bitN b m) (bitN a m)
        (F + 2*m + 1) c' _ _ _ ?_ ?_ ?_
      · exact ih F c' (SExpr.sub (.var "k") (.lit 1)) (.var "a") (.var "b")
          hsub (fun f => valN_var _ _ _ _ _ rfl) (fun f => valN_var _ _ _ _ _ rfl)
      · have h1 : F + 2*m + 1 = (F + 2*m) + 1 := by omega
        rw [h1]
        exact bit_value_gen de hlkB (F + 2*m) c' (.var "b") _ b m
          (valN_var _ _ _ _ _ rfl) (hsub _)
      · have h1 : F + 2*m + 1 = (F + 2*m) + 1 := by omega
        rw [h1]
        exact bit_value_gen de hlkB (F + 2*m) c' (.var "a") _ a m
          (valN_var _ _ _ _ _ rfl) (hsub _)

/-- **Anti-vacuity — the chain is reachable over the corpus's own `DefEnv`.**  All three
    lookups instantiate at `gidDefs`, and `k = 3` really enters the `maj3` nesting three times.
    A value lemma whose hypotheses no instance can meet proves nothing. -/
theorem gCarry_value_is_satisfiable (F : Nat) (c : Ctx) :
    SExpr.evalF gidDefs (F + 2*3 + 1) c (SExpr.app "gCarry" [.lit 3, .lit 5, .lit 3])
      = ((carryAtN 3 5 3 0 : Nat) : ℂ) :=
  gCarry_value_gen gidDefs gid_gCarry_lookup gid_maj3_lookup gid_bit_lookup 5 3
    3 F c _ _ _ (fun _ => evalF_lit_any _ _ _ _) (fun _ => evalF_lit_any _ _ _ _)
    (fun _ => evalF_lit_any _ _ _ _)

/-- The value is the library's carry. -/
theorem carryAtN_eq_adder_carry_at_3 :
    carryAtN 3 5 3 0 = (if Adder.carry false 3 (Nat.testBit 5) (Nat.testBit 3) then 1 else 0) :=
  carryAtN_eq_adder_carry 5 3 3

theorem gidGadgets_count : gidGadgets.length = 15 := rfl

theorem gidFinalCxReq_present :
    (gidFinalCxReq.assumes.isSome && gidFinalCxReq.ensures.isSome) = true := rfl

/-! ## §2 The stride-3 bands

`wires_strided_q` is the one band reader; these are its three instances at the Gidney layout.
They take the `DefEnv` and the fuel as arguments, so every later row quotes them rather than
re-deriving a band. -/

theorem wires_gid_read (de : DefEnv) (F : Nat) (c : Ctx) (N : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.lit 0) (SExpr.mul (SExpr.lit 3) (SExpr.var "n"))
          (SExpr.lit 3))
      = strideWires 0 3 N := by
  rw [wires_strided_q de F c _ _ _ 0 (3*N) 3 (evalF_lit_any _ _ _ _)
        (evalF_mul_nat _ _ _ _ _ 3 N (evalF_lit_any _ _ _ _) hn) (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_gid_target (de : DefEnv) (F : Nat) (c : Ctx) (N : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.lit 1)
          (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 1)) (SExpr.lit 3))
      = strideWires 1 3 N := by
  rw [wires_strided_q de F c _ _ _ 1 (3*N+1) 3 (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ (3*N) 1 (evalF_mul_nat _ _ _ _ _ 3 N (evalF_lit_any _ _ _ _) hn)
          (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

/-! ## §3 The circuit — obligation 1, over `gidGadgets`

The cell is a bare `CX` at two index expressions, so its lowering is `rfl` once the `0 + k` the
unroller emits is normalised.  `Nat.add 0 k` does not reduce at symbolic `k`; the pin must be
stated at `0 + k`. -/

abbrev fcBody : Circ :=
  Circ.CX (GExpr.mul (GExpr.lit 3) (GExpr.var "i"))
    (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))

theorem fcCell_lower (dim k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+6) (("i", 0+k) :: env)
        fcBody).toBaseCom [] dim venv 0
      = some (gateCom dim (Gate.CX (read_idx k) (target_idx k))) := by
  rw [Nat.zero_add]
  show some (Com.embedU (BaseUCom.CNOT (0 + 3*k) (0 + (3*k + 1)))) = _
  simp only [Nat.zero_add]
  show _ = some (gateCom dim (Gate.CX (3*k) (3*k+1)))
  rfl

/-! ## §2b `seq` association — the systematic mismatch between the library IR and a parse

A `.prog` body parses right-nested (`s₁ ⨾ (s₂ ⨾ s₃)`), and the two library families disagree
about which way they associate:

    cuccaro_MAJ  = seq (CX c b) (seq (CX c a) (CCX a b c))            right-nested  matches
    gidney_adder_bit_step_faithful_first
                 = seq (seq (CCX …) (CX …)) (CX …)                    left-nested   ✗ does not

That single fact is why `ccMAJ`/`ccAdder` pinned to their parse by `rfl` and why the Gidney bit
steps cannot: `gateCom` is a structural map, so a differently-associated `Gate` is a different
`BaseCom` term, and §12c pins a `gateCom` equality.

What rescues it is that `Gate.applyNat` is definitionally blind to the association — both sides
reduce to `applyNat c (applyNat b (applyNat a f))`.  So a row may take the right-nested gate that
matches its parse and still quote a library theorem stated over the left-nested one.
This is not a licence to ignore association: it is invisible to `applyNat` and visible to
`gateCom`.  Use it only to bridge an `applyNat` fact, never to claim two circuits are the same
term. -/

theorem applyNat_seq_assoc (a b c : Gate) (f : BasisFn) :
    Gate.applyNat (Gate.seq (Gate.seq a b) c) f
      = Gate.applyNat (Gate.seq a (Gate.seq b c)) f := rfl

/-- `gidney_final_cx_cascade` is `ascGate` (`BasisRail` §12b′) at the CX cell. Its recursion
`| 0 => I | n+1 => seq (cascade n) (cell n)` is that of `ascGate`, so the step is `rfl`; the three
cascades of `RippleCarryAdderDef.lean` have a special case at `1` and are not of this form. -/
theorem gidney_final_cx_eq_ascGate : ∀ n : Nat,
    gidney_final_cx_cascade n = ascGate (fun k => Gate.CX (read_idx k) (target_idx k)) n :=
  -- §12b‴ — the uniform recursion is `ascGate`, so both hypotheses are `rfl`.
  ascGate_of_recursion rfl (fun _ => rfl)

/-- **The parse of `gidFinalCxCascade` is `gidney_final_cx_cascade`.** -/
theorem gidFinalCx_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
        (Circ.call "gidFinalCxCascade" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidney_final_cx_cascade N)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt gidGadgets [] (F+6) (("i", 0+k) :: env)
            fcBody) N).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_unrollAsc_gate [] venv 0 _ (fun k => Gate.CX (read_idx k) (target_idx k))
        (fun k => fcCell_lower dim k F env venv) N, ← gidney_final_cx_eq_ascGate]

theorem gidFinalCx_lower (dim N : Nat) :
    (FormalRV.QParam.elabAt gidGadgets [] 8 [("n", N)]
        (Circ.call "gidFinalCxCascade" [GExpr.var "n"] MapExpr.idM)).toBaseCom
          [] dim [("n", N)] 0
      = some (gateCom dim (gidney_final_cx_cascade N)) :=
  gidFinalCx_lower_G dim N 0 _ _

/-! ## §4 The obligation, pinned by `rfl` -/

theorem gidFinalCx_binders : gidFinalCxReq.binders
    = [("a", some (SExpr.pow (.lit 2) (.var "n"))), ("b", some (SExpr.pow (.lit 2) (.var "n")))] :=
  rfl

theorem gidFinalCx_assumes : gidFinalCxReq.assumes
    = some { ket := .w (Writer.tensor
        (Writer.ketE (.var "a")
          (Band.strided Space.q (.lit 0) (SExpr.mul (.lit 3) (.var "n")) (.lit 3)))
        (Writer.ketE (.var "b")
          (Band.strided Space.q (.lit 1)
            (SExpr.add (SExpr.mul (.lit 3) (.var "n")) (.lit 1)) (.lit 3)))) } := rfl

theorem gidFinalCx_ensures : gidFinalCxReq.ensures
    = some { ket := .w (Writer.tensor
        (Writer.ketE (.var "a")
          (Band.strided Space.q (.lit 0) (SExpr.mul (.lit 3) (.var "n")) (.lit 3)))
        (Writer.ketE (SExpr.app "xorN" [.var "n", .var "a", .var "b"])
          (Band.strided Space.q (.lit 1)
            (SExpr.add (SExpr.mul (.lit 3) (.var "n")) (.lit 1)) (.lit 3)))) } := rfl

/-! ## §5 The row — the cascade stamps the sum bit, and no arithmetic is proved here

Obligation (B) is three quotes and nothing else:
    `gidney_final_cx_cascade_applyNat`   turns the `Gate` into the library post-state;
    `_target_action` / `_preserves_read` read that post-state per band;
    `testBit_xorNN`                      is the `define` side, already `DefEnv`-general. -/

theorem gidFinalCx_correct (F : Nat) (c : Ctx) (dim N : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hdim : 3*N + 2 ≤ dim) :
    specTriple gidFinalCxReq gidDefs (F + (N+1)) c dim
      (gateCom dim (gidney_final_cx_cascade N)) := by
  have hwt : Gate.WellTyped dim (gidney_final_cx_cascade N) :=
    Gate.WellTyped.mono (gidney_final_cx_cascade_wellTyped N N (le_refl N))
      (by unfold adder_n_qubits; omega)
  refine specTriple_of_gate_transplant gidFinalCxReq gidDefs (F + (N+1)) c dim
    (gidney_final_cx_cascade N) _ _
    (fun c' => writeBits (strideWires 1 3 N)
        (toN (SExpr.evalF gidDefs (F + (N+1)) c' (.var "b")))
        (writeBits (strideWires 0 3 N)
          (toN (SExpr.evalF gidDefs (F + (N+1)) c' (.var "a"))) (fun _ => false)))
    gidFinalCx_assumes gidFinalCx_ensures rfl rfl hwt ?_
  rw [gidFinalCx_binders]
  intro ja hja jb hjb
  set cc := (c.withVar "a" ((ja : Nat) : ℂ)).withVar "b" ((jb : Nat) : ℂ) with hcc
  have hn : ∀ f, SExpr.evalF gidDefs f cc (SExpr.var "n") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have ha : ∀ f, SExpr.evalF gidDefs f cc (SExpr.var "a") = ((ja : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hb : ∀ f, SExpr.evalF gidDefs f cc (SExpr.var "b") = ((jb : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hXN : toN (SExpr.evalF gidDefs (F + (N+1)) cc
      (SExpr.app "xorN" [.var "n", .var "a", .var "b"])) = xorNN N ja jb :=
    valN_toN (xorN_value_gen gidDefs gid_xorN_lookup gid_bit_lookup ja jb N F cc _ _ _ hn ha hb)
  -- the encoding, normalised once.  §12c hands the goal over with `enc` still an
  --   Unreduced beta-redex, so `rw` finds nothing; `simp only` beta-reduces first.
  set g := writeBits (strideWires 1 3 N) jb
            (writeBits (strideWires 0 3 N) ja (fun _ => false)) with hg
  have henc : writeBits (strideWires 1 3 N)
      (toN (SExpr.evalF gidDefs (F + (N+1)) cc (.var "b")))
      (writeBits (strideWires 0 3 N)
        (toN (SExpr.evalF gidDefs (F + (N+1)) cc (.var "a"))) (fun _ => false)) = g := by
    rw [hg, valN_toN (ha _), valN_toN (hb _)]
  -- the two bands, read off the encoding
  have hgr : ∀ j, j < N → g (read_idx j) = Nat.testBit ja j := by
    intro j hj
    show g (3*j) = _
    rw [hg, writeBits_stride_off 1 3 jb N _ (3*j) (by intro i hi; omega)]
    simpa using writeBits_stride_at 0 3 ja (by omega) N (fun _ => false) j hj
  have hgt : ∀ j, j < N → g (target_idx j) = Nat.testBit jb j := by
    intro j hj
    show g (3*j + 1) = _
    rw [hg, show 3*j + 1 = 1 + 3*j by omega]
    exact writeBits_stride_at 1 3 jb (by omega) N _ j hj
  refine ⟨?_, ?_⟩
  · -- (A) the encoding bridge — `basisOf (.tensor l r) = basisOf r ∘ basisOf l`, so the two
    --     `writeBits` compose in exactly this order.
    simp only [basisOf, wires_gid_read gidDefs (F + (N+1)) cc N (hn _),
               wires_gid_target gidDefs (F + (N+1)) cc N (hn _), henc]
  · -- (B) the old theorem, per cell — three quotes, no arithmetic.
    intro p hp
    simp only [writerCells, wires_gid_read gidDefs (F + (N+1)) cc N (hn _),
               wires_gid_target gidDefs (F + (N+1)) cc N (hn _), hXN,
               valN_toN (ha _), List.mem_append, List.mem_map] at hp
    simp only [henc]
    rcases hp with hp | hp
    · -- the read band — untouched by the cascade
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 0 3 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, gidney_final_cx_cascade_applyNat, Nat.zero_add]
      show gidney_final_cx_cascade_post_state N g (read_idx q.2) = _
      rw [gidney_final_cx_cascade_preserves_read N q.2 g]
      exact hgr q.2 hlt
    · -- the target band — XOR'd with the read bit
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 1 3 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, gidney_final_cx_cascade_applyNat]
      rw [show 1 + 3 * q.2 = target_idx q.2 by unfold target_idx; omega,
          gidney_final_cx_cascade_target_action N q.2 hlt g, hgt q.2 hlt, hgr q.2 hlt,
          testBit_xorNN ja jb N q.2 hlt]
      exact Bool.xor_comm _ _

theorem gidFinalCx_meets_its_spec (F : Nat) (c : Ctx) (dim N : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hdim : 3*N + 2 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt gidGadgets [] 8 [("n", N)]
            (Circ.call "gidFinalCxCascade" [GExpr.var "n"] MapExpr.idM)).toBaseCom
              [] dim [("n", N)] 0 = some C) :
    specTriple gidFinalCxReq gidDefs (F + (N+1)) c dim C := by
  rw [gidFinalCx_lower] at hC
  cases hC
  exact gidFinalCx_correct F c dim N hnc hdim

/-- Anti-vacuity at a real setting, `hC` from the corpus's own lowering. -/
theorem gidFinalCx_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) :
    specTriple gidFinalCxReq gidDefs (F + (2+1)) c 8
      (gateCom 8 (gidney_final_cx_cascade 2)) :=
  gidFinalCx_meets_its_spec F c 8 2 hnc (by omega) _ (gidFinalCx_lower 8 2)

/-! ## §5b The resource column

The rows above prove `specTriple`, the statement about states. This section proves `specCostOK` for
the `resource` block of the same gadget. `Circ.cost?` walks the elaborated `Circ` directly, without
`toBaseCom` or a `Gate` tree, so the resource column does not depend on the state column.

`specCostOK` checks five keys: `toffoli`, `t`, `clifford`, `rot` and `meas`. `ops` and `qubits` are
not checked: they reduce to `True`, which the two `trivial`s below close. -/

/-- §5b.1 The `resource` block as parsed from the `.prog`. -/
theorem gidFinalCx_resource_is_the_parse :
    gidFinalCxReq.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.var "n"), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.var "n"),
         (ResKey.qubits, SExpr.mul (SExpr.lit 2) (SExpr.var "n"))] := rfl

/-- §5b.2 The block is not empty. `specCostOK` is `∀ (k,v) ∈ b.resource, …`, so with an empty
`resource` list it would hold of every cost. -/
theorem gidFinalCx_resource_is_not_empty : gidFinalCxReq.resource ≠ [] := by
  rw [gidFinalCx_resource_is_the_parse]; simp

/-- §5b.3 **the priced parse.**  One `cost_unrollAsc_const` at the CX cell — no induction
    here; the loop walk is `Core.Ledger.unrollAsc`, derived once. -/
theorem gidFinalCx_cost (N F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
        (Circ.call "gidFinalCxCascade" [GExpr.lit N] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt gidGadgets [] (F+6) (("i", 0+k) :: env)
            fcBody) N).costN? 0 env [] = _
  rw [FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const env [] 0 { cliff := 1 }
    (fun _ => rfl) N]
  simp

/-- §5b.4 **the column.**  The parsed `resource` block, met by the priced parse. -/
theorem gidFinalCx_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK gidFinalCxReq gidDefs F c
    { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gidFinalCx_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops`    is not a `specCostOK` key — it dispatches to `True`.
  · trivial   -- `qubits` is not a `specCostOK` key — it dispatches to `True`.

/-- §5b.5 **the negative control — the column can refuse.**
    Everything above shows the parsed block is satisfied by the priced cost; none of it shows the
    block is capable of rejecting one.  With an empty `resource` list it would not have been.
    Stated at an arbitrary `Cost` whose `cliff` differs, so it is about the column and not about
    one unlucky number. -/
theorem gidFinalCx_resource_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ N) :
    ¬ specCostOK gidFinalCxReq gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.var "n") ∈ gidFinalCxReq.resource := by
    rw [gidFinalCx_resource_is_the_parse]; simp
  -- the type ascription is what reduces `specCostOK`'s `match` on the literal `ResKey.clifford`;
  -- without it the hypothesis stays a stuck `match` and no cast lemma applies.
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.var "n")) := h _ _ hmem
  rw [evalF_var_any, hn, ← toI_of_natCast_eq (m := N) rfl] at h2
  exact hk (by exact_mod_cast h2)

/-- §5b.6 and the control is inhabited: at `N = 2` the cost `{cliff := 5}` really is refused,
    so §5b.5 is not a statement about an empty family. -/
theorem gidFinalCx_refutes_five_at_two (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK gidFinalCxReq gidDefs F c { cliff := 5 } :=
  gidFinalCx_resource_refutes_a_wrong_clifford F c 2 hn { cliff := 5 } (by decide)

/-! ## §5c The leaf resource columns — seven rows, the same six pieces

A LEAF's cost is `rfl`.  Its body is a fixed list of primitives, so `elabAt` produces a closed
term and `Circ.cost?` folds it to a numeral — no loop rule, no `cost_seq`, nothing to compose.

The fuel must be a numeral.  `elabAt … (F+4) …` does not reduce (`F+4` is not a literal), so
the `rfl` fails with a bare metavariable mismatch that reads like a wrong cost.  Every statement
below uses a literal fuel and quantifies `env` instead — which is the stronger claim anyway.

`gidLastRevPatched` is stated at `i = m+1`, not at symbolic `i`.  It calls `gidLastRev`, whose
body is guarded by `if i ≠ 0`, so its cost genuinely differs at `i = 0` — the guard drops a CX.
Its `spec` says `requires 1 ≤ i`, and this is that hypothesis in the only form `elabAt` can act
on.  A symbolic-`i` statement here would be false, not merely unprovable. -/

qparmspec_def rFirst from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidFirst"

theorem gfirst_resource_is_the_parse :
    rFirst.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 3),
         (ResKey.qubits, SExpr.lit 5)] := rfl

theorem gfirst_resource_is_not_empty : rFirst.resource ≠ [] := by
  rw [gfirst_resource_is_the_parse]; simp

theorem gfirst_cost (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidFirst" [] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem gfirst_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rFirst gidDefs F c { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gfirst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops` is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

/-- Negative control — the column can refuse a wrong `clifford`. -/
theorem gfirst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK rFirst gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ rFirst.resource := by
    rw [gfirst_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def rFirstRev from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidFirstRev"

theorem gfrev_resource_is_the_parse :
    rFirstRev.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 3),
         (ResKey.qubits, SExpr.lit 5)] := rfl

theorem gfrev_resource_is_not_empty : rFirstRev.resource ≠ [] := by
  rw [gfrev_resource_is_the_parse]; simp

theorem gfrev_cost (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidFirstRev" [] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem gfrev_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rFirstRev gidDefs F c { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gfrev_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops` is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

/-- Negative control — the column can refuse a wrong `clifford`. -/
theorem gfrev_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK rFirstRev gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ rFirstRev.resource := by
    rw [gfrev_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def rInt from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidInterior"

theorem gint_resource_is_the_parse :
    rInt.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 3), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 4),
         (ResKey.qubits, SExpr.lit 6)] := rfl

theorem gint_resource_is_not_empty : rInt.resource ≠ [] := by
  rw [gint_resource_is_the_parse]; simp

theorem gint_cost (i : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidInterior" [GExpr.lit i] MapExpr.idM)) =
        some { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := rfl

theorem gint_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rInt gidDefs F c { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gint_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops` is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

/-- Negative control — the column can refuse a wrong `clifford`. -/
theorem gint_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 3) :
    ¬ specCostOK rInt gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 3) ∈ rInt.resource := by
    rw [gint_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 3)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def rIntRev from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidInteriorRev"

theorem gintrev_resource_is_the_parse :
    rIntRev.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 3), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 4),
         (ResKey.qubits, SExpr.lit 6)] := rfl

theorem gintrev_resource_is_not_empty : rIntRev.resource ≠ [] := by
  rw [gintrev_resource_is_the_parse]; simp

theorem gintrev_cost (i : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidInteriorRev" [GExpr.lit i] MapExpr.idM)) =
        some { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := rfl

theorem gintrev_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rIntRev gidDefs F c { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gintrev_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops` is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

/-- Negative control — the column can refuse a wrong `clifford`. -/
theorem gintrev_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 3) :
    ¬ specCostOK rIntRev gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 3) ∈ rIntRev.resource := by
    rw [gintrev_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 3)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def rFirstRevP from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidFirstRevPatched"

theorem gfrevp_resource_is_the_parse :
    rFirstRevP.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 3), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 4),
         (ResKey.qubits, SExpr.lit 5)] := rfl

theorem gfrevp_resource_is_not_empty : rFirstRevP.resource ≠ [] := by
  rw [gfrevp_resource_is_the_parse]; simp

theorem gfrevp_cost (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidFirstRevPatched" [] MapExpr.idM)) =
        some { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := rfl

theorem gfrevp_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rFirstRevP gidDefs F c { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gfrevp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops` is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

/-- Negative control — the column can refuse a wrong `clifford`. -/
theorem gfrevp_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 3) :
    ¬ specCostOK rFirstRevP gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 3) ∈ rFirstRevP.resource := by
    rw [gfrevp_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 3)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def rIntRevP from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidInteriorRevPatched"

theorem gintrevp_resource_is_the_parse :
    rIntRevP.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 4), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 5),
         (ResKey.qubits, SExpr.lit 6)] := rfl

theorem gintrevp_resource_is_not_empty : rIntRevP.resource ≠ [] := by
  rw [gintrevp_resource_is_the_parse]; simp

theorem gintrevp_cost (i : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidInteriorRevPatched" [GExpr.lit i] MapExpr.idM)) =
        some { t := 7, toff := 1, cliff := 4, rot := 0, meas := 0 } := rfl

theorem gintrevp_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rIntRevP gidDefs F c { t := 7, toff := 1, cliff := 4, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gintrevp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 4) (evalF_lit_any _ _ _ 4)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops` is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

/-- Negative control — the column can refuse a wrong `clifford`. -/
theorem gintrevp_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 4) :
    ¬ specCostOK rIntRevP gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 4) ∈ rIntRevP.resource := by
    rw [gintrevp_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 4)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 4) (evalF_lit_any _ _ _ 4)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def rLastRevP from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidLastRevPatched"

theorem glastrevp_resource_is_the_parse :
    rLastRevP.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 3),
         (ResKey.qubits, SExpr.lit 4)] := rfl

theorem glastrevp_resource_is_not_empty : rLastRevP.resource ≠ [] := by
  rw [glastrevp_resource_is_the_parse]; simp

theorem glastrevp_cost (m : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidLastRevPatched" [GExpr.lit (m+1)] MapExpr.idM)) =
        some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem glastrevp_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rLastRevP gidDefs F c { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [glastrevp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops` is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

/-- Negative control — the column can refuse a wrong `clifford`. -/
theorem glastrevp_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK rLastRevP gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ rLastRevP.resource := by
    rw [glastrevp_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)

end FormalRV.QParamSpec.CorpusArithGidney
