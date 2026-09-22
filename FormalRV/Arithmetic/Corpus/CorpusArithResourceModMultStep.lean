/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceModMultStep — ★★★★★
  **`mmStep`, THE ONE WINDOW OF `FormalRV/Arithmetic/ModMult/modmult.prog`.**

  ★ `mmStep` IS `ccCtrlModAddConst` AT THIS FILE'S FIXED WIRE LAYOUT — `base = 2`, `flag = 1`,
  control on multiplier bit `j` at wire `2·bits + 3 + j`, constant `(a·2^j) % N`.  So its whole
  column is a CITATION of `CorpusArithResourceCuccaroChain`, which closed `ccCtrlModAddConst`
  earlier this session.  Nothing arithmetic is proved here.

  ⚠ MEASURED FIRST.  At `(bits, N, a, j) = (4, 5, 3, 0)` the constant is `(3·1) % 5 = 3` and
  `Circ.cost?` reports `(t, toff, cliff) = (224, 32, 89)`; `modmult.prog` declares
  `56·bits = 224`, `8·bits = 32`, and
  `16·4 + 3 + 2·popc(4,3) + 4·popc(4,11) + 2·popc(4,13) = 64+3+4+12+6 = 89`.  AGREES.

  ## ⚠⚠ WHAT THIS FILE HAD TO ADD, AND WHY IT IS NOT A SECOND RAIL

  `ccCtrlModAddConst_cost` was stated with LITERAL arguments and, for the constant, in the shape
  `GExpr.lit (CC+1)` — because at a literal successor the guard reduces STRUCTURALLY, so its
  `show` went through by plain whnf.

  ⚠⚠ AND WRITING THIS FILE EXPOSED WHAT THAT `show` WAS HIDING.  `if not cst = 0` does **NOT**
  parse to `GPred.nonzero`: the parser emits `GPred.isZero` with the two BRANCHES SWAPPED —
  `Circ.ite (isZero cst) Circ.skip <body>` — exactly as it does for `ulAddrFlips`'s `% 2 = 0`.
  `CorpusArithResourceCuccaroChain.ccCtrlModAddConst_cost` names `GPred.nonzero` in its `show`
  and is nevertheless SOUND, because both forms whnf to the same branch at a literal argument and
  the theorem it states is about the real `Circ.call`.  But the intermediate it names is not the
  parse, and here — where `rfl` must prove a SYNTACTIC `substE` equality rather than reduce
  through `elabAt` — the difference is fatal.  ★ READ THE PARSE, NEVER THE SOURCE TEXT.

  `mmStep` passes `(a·2^j) % N`, an **EXPRESSION**, and `substE` substitutes without evaluating —
  so no `GExpr.lit` appears at that position at all.  §1 therefore restates the row at an
  arbitrary constant expression, with the guard discharged from `hnz : cstE.eval ≠ 0` instead of
  by reduction.  ★ THE LITERAL FORM IS THEN A ONE-LINE COROLLARY of the general one, so there is
  exactly one proof of the five-call composite in the tree and this file does not fork it.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS.  `ops` and `qubits` dispatch to `True`.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaroChain
import FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookupIter
import FormalRV.QParamSpec.CostCallLoop
open FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceModMultStep

open FormalRV.QParamSpec.CorpusArithResource (cucG)
open FormalRV.QParamSpec.CorpusArithResourceCuccaro (popcBody popc_value_gen)
open FormalRV.QParamSpec.CorpusArithResourceCuccaroChain
  (ccCondAdd_cost ccCompareConst_cost ccCondSub_cost ccCtrlCompareConst_cost)
open FormalRV.QParamSpec.BasisCostAlgebra (popcN cost_seq cost_add_eq)
open FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter (list_range_map_sum)

/-! ## §1 ★★★★★★ `ccCtrlModAddConst` AT AN ARBITRARY CONSTANT **EXPRESSION**

⚠ THE GUARD IS THE WHOLE DIFFICULTY.  `ccCtrlModAddConst`'s body is `if not cst = 0`, and the
literal-argument row discharged that by `rfl` — at `GExpr.lit (CC+1)` the elaborator's `GPred.eval`
computes `Nat.beq (Nat.succ CC) 0`, which reduces to `false` structurally.  A caller passing an
EXPRESSION gets `GExpr.lit v` for an opaque `v`, and no reduction is available: the guard has to be
discharged from a HYPOTHESIS that `v ≠ 0`.

★ That hypothesis is exactly `modmult.prog`'s own `requires 0 < (a * 2^j) % N`, so nothing is
being assumed that the `.prog` does not already demand. -/

theorem ccCtrlModAddConst_cost_G (F B BA NN FL : Nat) (cstE ctlE : GExpr) (env : VarEnv)
    (hnz : cstE.eval env [] ≠ 0) :
    Circ.cost? env [] (elabAt cucG [] (F+19) env
        (Circ.call "ccCtrlModAddConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, cstE, ctlE, GExpr.lit FL] MapExpr.idM))
      = some { t := 56*B, toff := 8*B,
               cliff := 16*B + 3 + 2 * popcN (cstE.eval env []) B + 4 * popcN (2^B - NN) B
                          + 2 * popcN (2^B - (cstE.eval env [])) B,
               rot := 0, meas := 0 } := by
  have hcx : Circ.cost? env [] (elabAt cucG [] (F+13) env
      (Circ.CX (GExpr.lit (ctlE.eval env [])) (GExpr.lit FL)))
      = some ({ cliff := 1 } : Cost) := rfl
  rw [FormalRV.QParam.elab_call_idM (genv := cucG) (aenv := ([] : ArrEnv)) (f := F+18)
        (env := env) (n := "ccCtrlModAddConst") rfl
        [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, cstE, ctlE, GExpr.lit FL] rfl]
  rw [show (Circ.substE _ _ : Circ)
      = (Circ.ite (GPred.isZero (GExpr.lit (cstE.eval env []))) Circ.skip
        (Circ.seq
          (Circ.call "ccCondAdd"
            [GExpr.lit B, GExpr.lit BA, GExpr.lit (cstE.eval env []),
             GExpr.lit (ctlE.eval env [])] MapExpr.idM)
          (Circ.seq
            (Circ.call "ccCompareConst"
              [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM)
            (Circ.seq
              (Circ.call "ccCondSub"
                [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM)
              (Circ.seq
                (Circ.call "ccCtrlCompareConst"
                  [GExpr.lit B, GExpr.lit BA, GExpr.lit (cstE.eval env []),
                   GExpr.lit (ctlE.eval env []), GExpr.lit FL] MapExpr.idM)
                (Circ.CX (GExpr.lit (ctlE.eval env [])) (GExpr.lit FL))))))) from rfl]
  rw [FormalRV.QParam.elab_ite_false cucG [] (F+17) env
    (show (GPred.isZero (GExpr.lit (cstE.eval env []))).eval env [] = false from by
      simpa [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hnz) _ _]
  show (Circ.seq
      (elabAt cucG [] (F+16) env (Circ.call "ccCondAdd"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit (cstE.eval env []),
         GExpr.lit (ctlE.eval env [])] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+15) env (Circ.call "ccCompareConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM))
        (Circ.seq
          (elabAt cucG [] (F+14) env (Circ.call "ccCondSub"
            [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM))
          (Circ.seq
            (elabAt cucG [] (F+13) env (Circ.call "ccCtrlCompareConst"
              [GExpr.lit B, GExpr.lit BA, GExpr.lit (cstE.eval env []),
               GExpr.lit (ctlE.eval env []), GExpr.lit FL] MapExpr.idM))
            (elabAt cucG [] (F+13) env
              (Circ.CX (GExpr.lit (ctlE.eval env [])) (GExpr.lit FL))))))).costN? 0 env [] = _
  refine Eq.trans
    (cost_seq (ccCondAdd_cost (F+4) B BA (cstE.eval env []) (ctlE.eval env []) env)
    (cost_seq (ccCompareConst_cost (F+3) B BA NN FL env)
      (cost_seq (ccCondSub_cost (F+1) B BA NN FL env)
        (cost_seq (ccCtrlCompareConst_cost F B BA (cstE.eval env []) (ctlE.eval env []) FL env)
          hcx)))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega


/-! ## §2 THE FILE, AS A PARSE -/

prog_env mmG from "FormalRV/Arithmetic/ModMult/modmult.prog"
qparmspec_defs mmD from "FormalRV/Arithmetic/ModMult/modmult.prog"

theorem mmG_is_the_file : mmG.length = 28 := rfl

theorem mm_popc_lookup : mmD.find? (fun p => p.1 == "popc")
    = some ("popc", { params := ["n","x"], body := popcBody }) := rfl

theorem mm_bit_lookup : mmD.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

/-- ★★★★★ `ccCtrlModAddConst`'s whole column, over `modmult.prog`'s OWN env.
    ⚠ `modmult.prog` opens `use ../Cuccaro/cuccaro.prog`, so this is the `rfl` transport again. -/
theorem ccCtrlModAddConst_cost_mm (F B BA NN FL : Nat) (cstE ctlE : GExpr) (env : VarEnv)
    (hnz : cstE.eval env [] ≠ 0) :
    Circ.cost? env [] (elabAt mmG [] (F+19) env
        (Circ.call "ccCtrlModAddConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, cstE, ctlE, GExpr.lit FL] MapExpr.idM))
      = some { t := 56*B, toff := 8*B,
               cliff := 16*B + 3 + 2 * popcN (cstE.eval env []) B + 4 * popcN (2^B - NN) B
                          + 2 * popcN (2^B - (cstE.eval env [])) B,
               rot := 0, meas := 0 } :=
  ccCtrlModAddConst_cost_G F B BA NN FL cstE ctlE env hnz


/-! ## §3 ★★★★★★ `mmStep` — one window of the multiplier -/

qparmspec_def rMS from "FormalRV/Arithmetic/ModMult/modmult.prog" for "mmStep"

/-- `(a · 2^j) % N`, as the `.prog` writes it. -/
abbrev cstS : SExpr :=
  SExpr.mod (SExpr.mul (SExpr.var "a") (SExpr.pow (SExpr.lit 2) (SExpr.var "j"))) (SExpr.var "N")

/-- `2^bits − <e>`. -/
abbrev subB (e : SExpr) : SExpr :=
  SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) e

/-- `popc(bits, <e>)`. -/
abbrev popcB (e : SExpr) : SExpr := SExpr.app "popc" [SExpr.var "bits", e]

theorem mmStep_resource_is_the_parse :
    rMS.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 8) (SExpr.var "bits")),
         (ResKey.t, SExpr.mul (SExpr.lit 56) (SExpr.var "bits")),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add
               (SExpr.add
                 (SExpr.add (SExpr.mul (SExpr.lit 16) (SExpr.var "bits")) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcB cstS)))
               (SExpr.mul (SExpr.lit 4) (popcB (subB (SExpr.var "N")))))
             (SExpr.mul (SExpr.lit 2) (popcB (subB cstS)))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add
               (SExpr.add
                 (SExpr.add (SExpr.mul (SExpr.lit 24) (SExpr.var "bits")) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcB cstS)))
               (SExpr.mul (SExpr.lit 4) (popcB (subB (SExpr.var "N")))))
             (SExpr.mul (SExpr.lit 2) (popcB (subB cstS)))),
         (ResKey.qubits,
           SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "bits")) (SExpr.lit 3))] := rfl

theorem mmStep_resource_is_not_empty : rMS.resource ≠ [] := by
  rw [mmStep_resource_is_the_parse]; simp

/-- ★★★★★ **THE PRICED PARSE.**  ⚠ `hnz` IS THE `.prog`'s OWN `requires 0 < (a·2^j) % N`. -/
theorem mmStep_cost (F B NN A J : Nat) (env : VarEnv) (hnz : (A * 2^J) % NN ≠ 0) :
    Circ.cost? env [] (elabAt mmG [] (F+20) env
        (Circ.call "mmStep" [GExpr.lit B, GExpr.lit NN, GExpr.lit A, GExpr.lit J] MapExpr.idM))
      = some { t := 56*B, toff := 8*B,
               cliff := 16*B + 3 + 2 * popcN ((A * 2^J) % NN) B + 4 * popcN (2^B - NN) B
                          + 2 * popcN (2^B - ((A * 2^J) % NN)) B,
               rot := 0, meas := 0 } := by
  have h := ccCtrlModAddConst_cost_mm F B 2 NN 1
    (GExpr.mod (GExpr.mul (GExpr.lit A) (GExpr.pow (GExpr.lit 2) (GExpr.lit J))) (GExpr.lit NN))
    (GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit 3)) (GExpr.lit J))
    env (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hnz)
  simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using h

/-! ### §3a the `clifford` line as a VALUE -/

/-- `(a·2^j) % N` as a value.  ⚠ `valN_mod` needs `0 < N`, which is the row's own `requires`. -/
theorem v_cst (F : Nat) (c : Ctx) (A J NN : Nat)
    (ha : c.lookupVar "a" = ((A : ℕ) : ℂ)) (hj : c.lookupVar "j" = ((J : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hpos : 0 < NN) :
    SExpr.evalF mmD F c cstS = ((((A * 2^J) % NN : Nat)) : ℂ) :=
  valN_mod mmD F c _ _ (A * 2^J) NN
    (valN_mul mmD F c _ _ A (2^J) (valN_var _ _ _ _ _ ha)
      (valN_pow mmD F c _ _ 2 J (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hj)))
    (valN_var _ _ _ _ _ hn) hpos

theorem v_ms (F : Nat) (c : Ctx) (B A J NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ))
    (hj : c.lookupVar "j" = ((J : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hpos : 0 < NN) (hleN : NN ≤ 2^B) (hleC : (A * 2^J) % NN ≤ 2^B) :
    SExpr.evalF mmD (F+2) c
        (SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add (SExpr.mul (SExpr.lit 16) (SExpr.var "bits")) (SExpr.lit 3))
              (SExpr.mul (SExpr.lit 2) (popcB cstS)))
            (SExpr.mul (SExpr.lit 4) (popcB (subB (SExpr.var "N")))))
          (SExpr.mul (SExpr.lit 2) (popcB (subB cstS))))
      = ((16*B + 3 + 2 * popcN ((A * 2^J) % NN) B + 4 * popcN (2^B - NN) B
            + 2 * popcN (2^B - ((A * 2^J) % NN)) B : Nat) : ℂ) := by
  have hpow : SExpr.evalF mmD (F+1) c (SExpr.pow (SExpr.lit 2) (SExpr.var "bits"))
      = ((2^B : Nat) : ℂ) :=
    valN_pow mmD (F+1) c _ _ 2 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb)
  have pc : SExpr.evalF mmD (F+2) c (popcB cstS) = ((popcN ((A * 2^J) % NN) B : Nat) : ℂ) :=
    popc_value_gen mmD mm_popc_lookup mm_bit_lookup F c _ _ B _
      (valN_var _ _ _ _ _ hb) (v_cst (F+1) c A J NN ha hj hn hpos)
  have pn : SExpr.evalF mmD (F+2) c (popcB (subB (SExpr.var "N")))
      = ((popcN (2^B - NN) B : Nat) : ℂ) :=
    popc_value_gen mmD mm_popc_lookup mm_bit_lookup F c _ _ B _
      (valN_var _ _ _ _ _ hb)
      (valN_sub mmD (F+1) c _ _ (2^B) NN hpow (valN_var _ _ _ _ _ hn) hleN)
  have pcs : SExpr.evalF mmD (F+2) c (popcB (subB cstS))
      = ((popcN (2^B - ((A * 2^J) % NN)) B : Nat) : ℂ) :=
    popc_value_gen mmD mm_popc_lookup mm_bit_lookup F c _ _ B _
      (valN_var _ _ _ _ _ hb)
      (valN_sub mmD (F+1) c _ _ (2^B) _ hpow (v_cst (F+1) c A J NN ha hj hn hpos) hleC)
  exact valN_add mmD (F+2) c _ _
    (16*B + 3 + 2 * popcN ((A * 2^J) % NN) B + 4 * popcN (2^B - NN) B) _
    (valN_add mmD (F+2) c _ _ (16*B + 3 + 2 * popcN ((A * 2^J) % NN) B) _
      (valN_add mmD (F+2) c _ _ (16*B + 3) _
        (valN_add mmD (F+2) c _ _ (16*B) 3
          (valN_mul mmD (F+2) c _ _ 16 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))
          (valN_lit _ _ _ _))
        (valN_mul mmD (F+2) c _ _ 2 _ (valN_lit _ _ _ _) pc))
      (valN_mul mmD (F+2) c _ _ 4 _ (valN_lit _ _ _ _) pn))
    (valN_mul mmD (F+2) c _ _ 2 _ (valN_lit _ _ _ _) pcs)

theorem mmStep_specCostOK (F : Nat) (c : Ctx) (B A J NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ))
    (hj : c.lookupVar "j" = ((J : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hpos : 0 < NN) (hleN : NN ≤ 2^B) (hleC : (A * 2^J) % NN ≤ 2^B) :
    specCostOK rMS mmD (F+2) c
      { t := 56*B, toff := 8*B,
        cliff := 16*B + 3 + 2 * popcN ((A * 2^J) % NN) B + 4 * popcN (2^B - NN) B
                   + 2 * popcN (2^B - ((A * 2^J) % NN)) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [mmStep_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 8*B)
      (valN_mul mmD (F+2) c _ _ 8 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))
  · exact toI_of_natCast_eq (m := 56*B)
      (valN_mul mmD (F+2) c _ _ 56 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))
  · exact toI_of_natCast_eq
      (m := 16*B + 3 + 2 * popcN ((A * 2^J) % NN) B + 4 * popcN (2^B - NN) B
              + 2 * popcN (2^B - ((A * 2^J) % NN)) B)
      (v_ms F c B A J NN hb ha hj hn hpos hleN hleC)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

theorem mmStep_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B A J NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ))
    (hj : c.lookupVar "j" = ((J : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hpos : 0 < NN) (hleN : NN ≤ 2^B) (hleC : (A * 2^J) % NN ≤ 2^B)
    (k : Cost)
    (hk : k.cliff ≠ 16*B + 3 + 2 * popcN ((A * 2^J) % NN) B + 4 * popcN (2^B - NN) B
             + 2 * popcN (2^B - ((A * 2^J) % NN)) B) :
    ¬ specCostOK rMS mmD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.add
        (SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (SExpr.lit 16) (SExpr.var "bits")) (SExpr.lit 3))
            (SExpr.mul (SExpr.lit 2) (popcB cstS)))
          (SExpr.mul (SExpr.lit 4) (popcB (subB (SExpr.var "N")))))
        (SExpr.mul (SExpr.lit 2) (popcB (subB cstS)))) ∈ rMS.resource := by
    rw [mmStep_resource_is_the_parse]; simp
  have h2 := h _ _ hmem
  rw [← toI_of_natCast_eq
        (m := 16*B + 3 + 2 * popcN ((A * 2^J) % NN) B + 4 * popcN (2^B - NN) B
                + 2 * popcN (2^B - ((A * 2^J) % NN)) B)
        (v_ms F c B A J NN hb ha hj hn hpos hleN hleC)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at the MEASURED point `(bits, N, a, j) = (4, 5, 3, 0)`: the constant is `3`, so the
    true `clifford` is `64 + 3 + 2·2 + 4·3 + 2·3 = 89`, which is what `Circ.cost?` printed. -/
theorem mmStep_refutes_five_at_the_measured_point (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((3 : ℕ) : ℂ))
    (hj : c.lookupVar "j" = ((0 : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rMS mmD (F+2) c { cliff := 5 } :=
  mmStep_refutes_a_wrong_clifford F c 4 3 0 5 hb ha hj hn (by decide) (by decide) (by decide)
    { cliff := 5 } (by decide)

theorem the_measured_mmStep_clifford :
    16*4 + 3 + 2 * popcN ((3 * 2^0) % 5) 4 + 4 * popcN (2^4 - 5) 4
      + 2 * popcN (2^4 - ((3 * 2^0) % 5)) 4 = 89 := by decide

#print axioms ccCtrlModAddConst_cost_G
#print axioms mmStep_cost
#print axioms mmStep_specCostOK
#print axioms mmStep_refutes_a_wrong_clifford



/-! ## §4 ★★★★★★ `mmConstGate` — THE Σ OVER WINDOWS, AND THE `nz` GUARD AS A VALUE

★ `for 0 ≤ j < bits: mmStep(bits, N, a, j)`.  The cell's cost VARIES with `j` (through the window
constant `(a·2^j) % N`), so this is `CostCallLoop.cost_call_forRange_sum_env` — the same shape
`ulMultiIteration` and `wdWindowedMul` use.

⚠⚠ **THE HANDOFF SAID "no `valN_*` rule for that arm exists yet" AND THAT WAS WRONG.**
`BasisRail.valN_iteCmp_eq` (`Rail.lean:565`) is exactly the `=`-tested conditional rule, and
`nz(x) = if x = 0 then 0 else 1` parses to `SExpr.iteCmp CmpOp.eq (var "x") (lit 0) (lit 0)
(lit 1)`.  ★ I wrote that refusal MYSELF, hours earlier, and it was falsified by one `grep` for the
constructor name — which is precisely the habit §3 of the handoff exists to enforce.  A refusal is
a hypothesis even when you are the one who filed it.

★ WHY THE `nz` IS THERE AT ALL.  A window whose constant vanishes does not fire — `mmStep` bottoms
out in `ccCtrlModAddConst`'s `if not cst = 0` guard and costs NOTHING — so an unconditional Σ would
be FALSE at such a window.  Under this row's own `requires (∀ w < bits . 0 < (a·2^w) % N)` every
factor is `1` and the Σ is the plain one; the `nz` is what keeps the line true when the hypothesis
is dropped. -/

/-- the `nz` body, read out of the parse. -/
abbrev nzBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (SExpr.var "x") (SExpr.lit 0) (SExpr.lit 0) (SExpr.lit 1)

theorem mm_nz_lookup : mmD.find? (fun p => p.1 == "nz")
    = some ("nz", { params := ["x"], body := nzBody }) := rfl

theorem nz_unfold (F : Nat) (c : Ctx) (Xe : SExpr) :
    SExpr.evalF mmD (F+1) c (SExpr.app "nz" [Xe])
      = SExpr.evalF mmD F { c with vars := [("x", SExpr.evalF mmD F c Xe)] ++ c.vars } nzBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [mm_nz_lookup]; rfl

/-- ★★★★★ **`nz(e) = 1` WHENEVER `e ≠ 0`.**  ⚠ The `then` branch is discharged VACUOUSLY
    (`absurd`), which is the honest shape: the rule's `hthen` is an IMPLICATION, so a lane that
    knows the test fails never has to say what the other branch would give. -/
theorem v_nz_pos (F : Nat) (c : Ctx) (Xe : SExpr) (v : Nat)
    (hv : SExpr.evalF mmD F c Xe = ((v : ℕ) : ℂ)) (hnz : v ≠ 0) :
    SExpr.evalF mmD (F+1) c (SExpr.app "nz" [Xe]) = ((1 : ℕ) : ℂ) := by
  rw [nz_unfold F c Xe, hv]
  exact valN_iteCmp_eq mmD F _ _ _ _ _ v 0 1
    (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _)
    (fun h => absurd h hnz) (fun _ => valN_lit _ _ _ _)

/-- ⚠⚠ ANTI-VACUITY — the rule really DISCRIMINATES.  At `x = 0` the same `define` reads `0`, so
    `v_nz_pos`'s `hnz` is load-bearing and not bureaucracy. -/
theorem v_nz_zero (F : Nat) (c : Ctx) :
    SExpr.evalF mmD (F+1) c (SExpr.app "nz" [SExpr.lit 0]) = ((0 : ℕ) : ℂ) := by
  rw [nz_unfold F c (SExpr.lit 0), valN_lit]
  exact valN_iteCmp_eq mmD F _ _ _ _ _ 0 0 0
    (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _)
    (fun _ => valN_lit _ _ _ _) (fun h => absurd rfl h)

/-- one window's `clifford`, as a function of the window index. -/
abbrev mmCliff (B A NN j : Nat) : Nat :=
  16*B + 3 + 2 * popcN ((A * 2^j) % NN) B + 4 * popcN (2^B - NN) B
    + 2 * popcN (2^B - ((A * 2^j) % NN)) B

/-- ★ `mmStep`'s cost at a general window INDEX — `mmConstGate`'s loop passes the binder, not a
    literal, and a literal-only lemma cannot instantiate `hcell`. -/
theorem mmStep_cost_G (F B NN A : Nat) (jE : GExpr) (env : VarEnv)
    (hnz : (A * 2^(jE.eval env [])) % NN ≠ 0) :
    Circ.cost? env [] (elabAt mmG [] (F+20) env
        (Circ.call "mmStep" [GExpr.lit B, GExpr.lit NN, GExpr.lit A, jE] MapExpr.idM))
      = some { t := 56*B, toff := 8*B, cliff := mmCliff B A NN (jE.eval env []),
               rot := 0, meas := 0 } := by
  have h := ccCtrlModAddConst_cost_mm F B 2 NN 1
    (GExpr.mod (GExpr.mul (GExpr.lit A)
      (GExpr.pow (GExpr.lit 2) (GExpr.lit (jE.eval env [])))) (GExpr.lit NN))
    (GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit 3))
      (GExpr.lit (jE.eval env [])))
    env (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hnz)
  simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, mmCliff] using h

qparmspec_def rMC from "FormalRV/Arithmetic/ModMult/modmult.prog" for "mmConstGate"

/-- `(a · 2^j) % N` at the loop binder, as an `SExpr`. -/
abbrev cstJ : SExpr :=
  SExpr.mod (SExpr.mul (SExpr.var "a") (SExpr.pow (SExpr.lit 2) (SExpr.var "j"))) (SExpr.var "N")

/-- the per-window summand of the `clifford` line. -/
abbrev mcSummand : SExpr :=
  SExpr.mul (SExpr.app "nz" [cstJ])
    (SExpr.add
      (SExpr.add
        (SExpr.add
          (SExpr.add (SExpr.mul (SExpr.lit 16) (SExpr.var "bits")) (SExpr.lit 3))
          (SExpr.mul (SExpr.lit 2) (popcB cstJ)))
        (SExpr.mul (SExpr.lit 4) (popcB (subB (SExpr.var "N")))))
      (SExpr.mul (SExpr.lit 2) (popcB (subB cstJ))))

theorem mmConstGate_resource_is_the_parse :
    rMC.resource
      = [(ResKey.toffoli,
           SExpr.sum "j" (SExpr.var "bits")
             (SExpr.mul (SExpr.app "nz" [cstJ])
               (SExpr.mul (SExpr.lit 8) (SExpr.var "bits")))),
         (ResKey.t,
           SExpr.sum "j" (SExpr.var "bits")
             (SExpr.mul (SExpr.app "nz" [cstJ])
               (SExpr.mul (SExpr.lit 56) (SExpr.var "bits")))),
         (ResKey.clifford, SExpr.sum "j" (SExpr.var "bits") mcSummand),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.sum "j" (SExpr.var "bits")
             (SExpr.mul (SExpr.app "nz" [cstJ])
               (SExpr.add
                 (SExpr.add
                   (SExpr.add
                     (SExpr.add (SExpr.mul (SExpr.lit 24) (SExpr.var "bits")) (SExpr.lit 3))
                     (SExpr.mul (SExpr.lit 2) (popcB cstJ)))
                   (SExpr.mul (SExpr.lit 4) (popcB (subB (SExpr.var "N")))))
                 (SExpr.mul (SExpr.lit 2) (popcB (subB cstJ))))))] := rfl

theorem mmConstGate_resource_is_not_empty : rMC.resource ≠ [] := by
  rw [mmConstGate_resource_is_the_parse]; simp

/-- ★★★★★★ **THE PRICED PARSE.**  ⚠ `hall` IS THE `.prog`'s OWN
    `requires (∀ w < bits . 0 < (a·2^w) % N)`. -/
theorem mmConstGate_cost (F B NN A : Nat) (env : VarEnv)
    (hall : ∀ w, (A * 2^w) % NN ≠ 0) :
    Circ.cost? env [] (elabAt mmG [] (F+26) env
        (Circ.call "mmConstGate" [GExpr.lit B, GExpr.lit NN, GExpr.lit A] MapExpr.idM))
      = some { t := ∑ _j ∈ Finset.range B, 56*B,
               toff := ∑ _j ∈ Finset.range B, 8*B,
               cliff := ∑ j ∈ Finset.range B, mmCliff B A NN j,
               rot := 0, meas := 0 } := by
  have hstep := FormalRV.QParamSpec.CostCallLoop.cost_call_forRange_sum_env
    (genv := mmG) (aenv := ([] : ArrEnv)) env env (F+24) 24
    (name := "mmConstGate") rfl
    [GExpr.lit B, GExpr.lit NN, GExpr.lit A]
    (m := MapExpr.idM) rfl rfl
    (v := "j") (lo := GExpr.lit 0) (hi := GExpr.lit B)
    (cell := Circ.call "mmStep"
      [GExpr.lit B, GExpr.lit NN, GExpr.lit A, GExpr.var "j"] MapExpr.idM)
    rfl (by omega) rfl
    (fun j => ({ t := 56*B, toff := 8*B, cliff := mmCliff B A NN (0+j),
                 rot := 0, meas := 0 } : Cost))
    (fun j => mmStep_cost_G (F+4) B NN A (GExpr.var "j") (("j", 0 + j) :: env)
      (hall (0+j)))
  refine Eq.trans hstep ?_
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]

/-! ### §4a THE SPEC SIDE -/

/-- `(a·2^j) % N` at the loop binder, as a value. -/
theorem v_cstJ (F : Nat) (c : Ctx) (A NN j : Nat)
    (ha : c.lookupVar "a" = ((A : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hpos : 0 < NN) :
    SExpr.evalF mmD F (c.withVar "j" ((j : ℕ) : ℂ)) cstJ = ((((A * 2^j) % NN : Nat)) : ℂ) := by
  have ha' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "a" = ((A : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using ha
  have hn' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "N" = ((NN : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hj' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "j" = ((j : ℕ) : ℂ) := by
    simp [Ctx.withVar, Ctx.lookupVar]
  exact valN_mod mmD F _ _ _ (A * 2^j) NN
    (valN_mul mmD F _ _ _ A (2^j) (valN_var _ _ _ _ _ ha')
      (valN_pow mmD F _ _ _ 2 j (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hj')))
    (valN_var _ _ _ _ _ hn') hpos

/-- ★ the `clifford` SUMMAND at window `j` — `nz(…)·(…)` with the `nz` evaluated to `1`. -/
theorem v_mcSummand (F : Nat) (c : Ctx) (B A NN j : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hpos : 0 < NN) (hleN : NN ≤ 2^B)
    (hleC : (A * 2^j) % NN ≤ 2^B) (hnz : (A * 2^j) % NN ≠ 0) :
    SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) mcSummand
      = ((mmCliff B A NN j : Nat) : ℂ) := by
  have hb' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "bits" = ((B : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hb
  have hn' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "N" = ((NN : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hpow : SExpr.evalF mmD (F+1) (c.withVar "j" ((j : ℕ) : ℂ))
      (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) = ((2^B : Nat) : ℂ) :=
    valN_pow mmD (F+1) _ _ _ 2 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb')
  have pc : SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) (popcB cstJ)
      = ((popcN ((A * 2^j) % NN) B : Nat) : ℂ) :=
    popc_value_gen mmD mm_popc_lookup mm_bit_lookup F _ _ _ B _
      (valN_var _ _ _ _ _ hb') (v_cstJ (F+1) c A NN j ha hn hpos)
  have pn : SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) (popcB (subB (SExpr.var "N")))
      = ((popcN (2^B - NN) B : Nat) : ℂ) :=
    popc_value_gen mmD mm_popc_lookup mm_bit_lookup F _ _ _ B _
      (valN_var _ _ _ _ _ hb')
      (valN_sub mmD (F+1) _ _ _ (2^B) NN hpow (valN_var _ _ _ _ _ hn') hleN)
  have pcs : SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) (popcB (subB cstJ))
      = ((popcN (2^B - ((A * 2^j) % NN)) B : Nat) : ℂ) :=
    popc_value_gen mmD mm_popc_lookup mm_bit_lookup F _ _ _ B _
      (valN_var _ _ _ _ _ hb')
      (valN_sub mmD (F+1) _ _ _ (2^B) _ hpow (v_cstJ (F+1) c A NN j ha hn hpos) hleC)
  have hnzv : SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) (SExpr.app "nz" [cstJ])
      = ((1 : ℕ) : ℂ) :=
    v_nz_pos (F+1) _ cstJ _ (v_cstJ (F+1) c A NN j ha hn hpos) hnz
  have hbody : SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ))
      (SExpr.add
        (SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (SExpr.lit 16) (SExpr.var "bits")) (SExpr.lit 3))
            (SExpr.mul (SExpr.lit 2) (popcB cstJ)))
          (SExpr.mul (SExpr.lit 4) (popcB (subB (SExpr.var "N")))))
        (SExpr.mul (SExpr.lit 2) (popcB (subB cstJ))))
      = ((mmCliff B A NN j : Nat) : ℂ) :=
    valN_add mmD (F+2) _ _ _
      (16*B + 3 + 2 * popcN ((A * 2^j) % NN) B + 4 * popcN (2^B - NN) B) _
      (valN_add mmD (F+2) _ _ _ (16*B + 3 + 2 * popcN ((A * 2^j) % NN) B) _
        (valN_add mmD (F+2) _ _ _ (16*B + 3) _
          (valN_add mmD (F+2) _ _ _ (16*B) 3
            (valN_mul mmD (F+2) _ _ _ 16 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb'))
            (valN_lit _ _ _ _))
          (valN_mul mmD (F+2) _ _ _ 2 _ (valN_lit _ _ _ _) pc))
        (valN_mul mmD (F+2) _ _ _ 4 _ (valN_lit _ _ _ _) pn))
      (valN_mul mmD (F+2) _ _ _ 2 _ (valN_lit _ _ _ _) pcs)
  have := valN_mul mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) _ _ 1 (mmCliff B A NN j) hnzv hbody
  simpa using this

/-- ★ the `toffoli`/`t` summands — `nz(…)·(m·bits)`, i.e. `m·bits` under the guard. -/
theorem v_mcLin (F : Nat) (c : Ctx) (B A NN j m : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hpos : 0 < NN) (hnz : (A * 2^j) % NN ≠ 0) :
    SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ))
        (SExpr.mul (SExpr.app "nz" [cstJ]) (SExpr.mul (SExpr.lit m) (SExpr.var "bits")))
      = ((m*B : Nat) : ℂ) := by
  have hb' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "bits" = ((B : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hb
  have hnzv : SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) (SExpr.app "nz" [cstJ])
      = ((1 : ℕ) : ℂ) :=
    v_nz_pos (F+1) _ cstJ _ (v_cstJ (F+1) c A NN j ha hn hpos) hnz
  have := valN_mul mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) _ _ 1 (m*B) hnzv
    (valN_mul mmD (F+2) _ _ _ m B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb'))
  simpa using this

theorem mmConstGate_specCostOK (F : Nat) (c : Ctx) (B A NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hpos : 0 < NN) (hleN : NN ≤ 2^B)
    (hleC : ∀ j, (A * 2^j) % NN ≤ 2^B) (hall : ∀ j, (A * 2^j) % NN ≠ 0) :
    specCostOK rMC mmD (F+2) c
      { t := ∑ _j ∈ Finset.range B, 56*B,
        toff := ∑ _j ∈ Finset.range B, 8*B,
        cliff := ∑ j ∈ Finset.range B, mmCliff B A NN j,
        rot := 0, meas := 0 } := by
  have hbd : toN (SExpr.evalF mmD (F+2) c (SExpr.var "bits")) = B :=
    valN_toN (valN_var _ _ _ _ _ hb)
  have hlin : ∀ m : Nat, SExpr.evalF mmD (F+2) c
      (SExpr.sum "j" (SExpr.var "bits")
        (SExpr.mul (SExpr.app "nz" [cstJ]) (SExpr.mul (SExpr.lit m) (SExpr.var "bits"))))
      = (((∑ _j ∈ Finset.range B, m*B : Nat)) : ℂ) := by
    intro m
    rw [evalF_sum_nat mmD (F+2) c "j" _ _ B (fun _ => m*B) hbd
      (fun j _ => v_mcLin F c B A NN j m hb ha hn hpos (hall j)), list_range_map_sum]
  have hcl : SExpr.evalF mmD (F+2) c (SExpr.sum "j" (SExpr.var "bits") mcSummand)
      = (((∑ j ∈ Finset.range B, mmCliff B A NN j : Nat)) : ℂ) := by
    rw [evalF_sum_nat mmD (F+2) c "j" _ _ B (fun j => mmCliff B A NN j) hbd
      (fun j _ => v_mcSummand F c B A NN j hb ha hn hpos hleN (hleC j) (hall j)),
      list_range_map_sum]
  intro key val hmem
  rw [mmConstGate_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := ∑ _j ∈ Finset.range B, 8*B) (hlin 8)
  · exact toI_of_natCast_eq (m := ∑ _j ∈ Finset.range B, 56*B) (hlin 56)
  · exact toI_of_natCast_eq (m := ∑ j ∈ Finset.range B, mmCliff B A NN j) hcl
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

theorem mmConstGate_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B A NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hpos : 0 < NN) (hleN : NN ≤ 2^B)
    (hleC : ∀ j, (A * 2^j) % NN ≤ 2^B) (hall : ∀ j, (A * 2^j) % NN ≠ 0)
    (k : Cost) (hk : k.cliff ≠ ∑ j ∈ Finset.range B, mmCliff B A NN j) :
    ¬ specCostOK rMC mmD (F+2) c k := by
  intro h
  have hbd : toN (SExpr.evalF mmD (F+2) c (SExpr.var "bits")) = B :=
    valN_toN (valN_var _ _ _ _ _ hb)
  have hcl : SExpr.evalF mmD (F+2) c (SExpr.sum "j" (SExpr.var "bits") mcSummand)
      = (((∑ j ∈ Finset.range B, mmCliff B A NN j : Nat)) : ℂ) := by
    rw [evalF_sum_nat mmD (F+2) c "j" _ _ B (fun j => mmCliff B A NN j) hbd
      (fun j _ => v_mcSummand F c B A NN j hb ha hn hpos hleN (hleC j) (hall j)),
      list_range_map_sum]
  have hmem : (ResKey.clifford, SExpr.sum "j" (SExpr.var "bits") mcSummand) ∈ rMC.resource := by
    rw [mmConstGate_resource_is_the_parse]; simp
  have h2 := h _ _ hmem
  rw [← toI_of_natCast_eq (m := ∑ j ∈ Finset.range B, mmCliff B A NN j) hcl] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at the MEASURED point `(bits, N, a) = (4, 5, 3)`: the four windows carry constants
    `3, 1, 2, 4` and cost `89 + 89 + 87 + 85 = 350`, which is what `Circ.cost?` printed. -/
theorem the_measured_mmConstGate_clifford :
    (∑ j ∈ Finset.range 4, mmCliff 4 3 5 j) = 350 := by decide

/-- ★ AND THE FOUR WINDOWS REALLY DIFFER — `[89, 89, 87, 85]`, not four copies of one number.  A
    row whose Σ had collapsed to `bits · <one window>` would pass at neither. -/
theorem the_four_windows_differ :
    mmCliff 4 3 5 0 = 89 ∧ mmCliff 4 3 5 1 = 89
      ∧ mmCliff 4 3 5 2 = 87 ∧ mmCliff 4 3 5 3 = 85 := by decide

#print axioms v_nz_pos
#print axioms v_nz_zero
#print axioms mmConstGate_cost
#print axioms mmConstGate_specCostOK
#print axioms mmConstGate_refutes_a_wrong_clifford



/-! ## §5 ★★★★★★ `mmInPlace` — A REFUTED ROW, REPAIRED AND THEN PROVED

⚠⚠⚠ **THE `.prog` LINE WAS WRONG AND IT IS EDITED.**  `clifford`/`ops` read
`Σ j < bits . ((nz(a…) + nz(b…)) * ((16 * bits) + 3))` — ONE sum over a COMBINED `nz`, with the
per-window factor rounded to the skeleton and all four popcount layers dropped.

★ **THE COMBINED SUM IS WHY THE DEFECT SURVIVED.**  While the factor was constant it could be
pulled out of both halves, so `nz(a…) + nz(b…)` looked like a saving.  It is not: the two halves
run at DIFFERENT constants (`a` and `(N − ainv) % N`), so their popcounts differ and one shared
term cannot serve both.  §5.4 proves that as a THEOREM — the old expression is equal at two points
where the circuit is not.

⚠ `toffoli`/`t` were NOT touched and were always right: their per-window factor really is constant
(`8·bits`, `56·bits`), so the combined `nz` sum is honest there.  A "repair" that had rewritten
them would have been damage. -/

/-- `((N − ainv) % N · 2^j) % N` — the SECOND window constant, as the `.prog` writes it. -/
abbrev cstB : SExpr :=
  SExpr.mod (SExpr.mul (SExpr.mod (SExpr.sub (SExpr.var "N") (SExpr.var "ainv")) (SExpr.var "N"))
    (SExpr.pow (SExpr.lit 2) (SExpr.var "j"))) (SExpr.var "N")

/-- the per-window body, general in the constant.  ⚠ `mcSummand` (§4) IS `mcSummandOf 16 cstJ`. -/
abbrev mcBody (m : Nat) (cst : SExpr) : SExpr :=
  SExpr.add
    (SExpr.add
      (SExpr.add
        (SExpr.add (SExpr.mul (SExpr.lit m) (SExpr.var "bits")) (SExpr.lit 3))
        (SExpr.mul (SExpr.lit 2) (popcB cst)))
      (SExpr.mul (SExpr.lit 4) (popcB (subB (SExpr.var "N")))))
    (SExpr.mul (SExpr.lit 2) (popcB (subB cst)))

abbrev mcSummandOf (m : Nat) (cst : SExpr) : SExpr :=
  SExpr.mul (SExpr.app "nz" [cst]) (mcBody m cst)

/-- §5.1 ★ the summand as a VALUE, GENERAL IN THE CONSTANT — one derivation serving both halves.
    ⚠ That it CAN be general in the constant is exactly what the old `.prog` line got wrong: it is
    general in the constant's VALUE, not free of it. -/
theorem v_mcSummandOf (F : Nat) (c : Ctx) (B NN CV j : Nat) (cst : SExpr)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hcv : SExpr.evalF mmD (F+1) (c.withVar "j" ((j : ℕ) : ℂ)) cst = ((CV : ℕ) : ℂ))
    (hleN : NN ≤ 2^B) (hleC : CV ≤ 2^B) (hnz : CV ≠ 0) :
    SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) (mcSummandOf 16 cst)
      = ((16*B + 3 + 2 * popcN CV B + 4 * popcN (2^B - NN) B
            + 2 * popcN (2^B - CV) B : Nat) : ℂ) := by
  have hb' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "bits" = ((B : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hb
  have hn' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "N" = ((NN : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hpow : SExpr.evalF mmD (F+1) (c.withVar "j" ((j : ℕ) : ℂ))
      (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) = ((2^B : Nat) : ℂ) :=
    valN_pow mmD (F+1) _ _ _ 2 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb')
  have pc : SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) (popcB cst)
      = ((popcN CV B : Nat) : ℂ) :=
    popc_value_gen mmD mm_popc_lookup mm_bit_lookup F _ _ _ B _
      (valN_var _ _ _ _ _ hb') hcv
  have pn : SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) (popcB (subB (SExpr.var "N")))
      = ((popcN (2^B - NN) B : Nat) : ℂ) :=
    popc_value_gen mmD mm_popc_lookup mm_bit_lookup F _ _ _ B _
      (valN_var _ _ _ _ _ hb')
      (valN_sub mmD (F+1) _ _ _ (2^B) NN hpow (valN_var _ _ _ _ _ hn') hleN)
  have pcs : SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) (popcB (subB cst))
      = ((popcN (2^B - CV) B : Nat) : ℂ) :=
    popc_value_gen mmD mm_popc_lookup mm_bit_lookup F _ _ _ B _
      (valN_var _ _ _ _ _ hb')
      (valN_sub mmD (F+1) _ _ _ (2^B) CV hpow hcv hleC)
  have hnzv : SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) (SExpr.app "nz" [cst])
      = ((1 : ℕ) : ℂ) := v_nz_pos (F+1) _ cst _ hcv hnz
  have hbody : SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) (mcBody 16 cst)
      = ((16*B + 3 + 2 * popcN CV B + 4 * popcN (2^B - NN) B
            + 2 * popcN (2^B - CV) B : Nat) : ℂ) :=
    valN_add mmD (F+2) _ _ _
      (16*B + 3 + 2 * popcN CV B + 4 * popcN (2^B - NN) B) _
      (valN_add mmD (F+2) _ _ _ (16*B + 3 + 2 * popcN CV B) _
        (valN_add mmD (F+2) _ _ _ (16*B + 3) _
          (valN_add mmD (F+2) _ _ _ (16*B) 3
            (valN_mul mmD (F+2) _ _ _ 16 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb'))
            (valN_lit _ _ _ _))
          (valN_mul mmD (F+2) _ _ _ 2 _ (valN_lit _ _ _ _) pc))
        (valN_mul mmD (F+2) _ _ _ 4 _ (valN_lit _ _ _ _) pn))
      (valN_mul mmD (F+2) _ _ _ 2 _ (valN_lit _ _ _ _) pcs)
  have := valN_mul mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) _ _ 1
    (16*B + 3 + 2 * popcN CV B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - CV) B) hnzv hbody
  simpa using this

/-- §5.2 the SECOND constant as a value. -/
theorem v_cstB (F : Nat) (c : Ctx) (NN AI j : Nat)
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hai : c.lookupVar "ainv" = ((AI : ℕ) : ℂ))
    (hle : AI ≤ NN) (hpos : 0 < NN) :
    SExpr.evalF mmD F (c.withVar "j" ((j : ℕ) : ℂ)) cstB
      = (((((NN - AI) % NN * 2^j) % NN : Nat)) : ℂ) := by
  have hn' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "N" = ((NN : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hai' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "ainv" = ((AI : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hai
  have hj' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "j" = ((j : ℕ) : ℂ) := by
    simp [Ctx.withVar, Ctx.lookupVar]
  exact valN_mod mmD F _ _ _ ((NN - AI) % NN * 2^j) NN
    (valN_mul mmD F _ _ _ ((NN - AI) % NN) (2^j)
      (valN_mod mmD F _ _ _ (NN - AI) NN
        (valN_sub mmD F _ _ _ NN AI (valN_var _ _ _ _ _ hn') (valN_var _ _ _ _ _ hai') hle)
        (valN_var _ _ _ _ _ hn') hpos)
      (valN_pow mmD F _ _ _ 2 j (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hj')))
    (valN_var _ _ _ _ _ hn') hpos

/-! ### §5.3 THE COLUMN -/

qparmspec_def rMIP from "FormalRV/Arithmetic/ModMult/modmult.prog" for "mmInPlace"

/-- the combined `nz` factor the (correct) `toffoli`/`t` keys use. -/
abbrev nzPair : SExpr := SExpr.add (SExpr.app "nz" [cstJ]) (SExpr.app "nz" [cstB])

theorem mmInPlace_resource_is_the_parse :
    rMIP.resource
      = [(ResKey.toffoli,
           SExpr.sum "j" (SExpr.var "bits")
             (SExpr.mul nzPair (SExpr.mul (SExpr.lit 8) (SExpr.var "bits")))),
         (ResKey.t,
           SExpr.sum "j" (SExpr.var "bits")
             (SExpr.mul nzPair (SExpr.mul (SExpr.lit 56) (SExpr.var "bits")))),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "bits"))
               (SExpr.sum "j" (SExpr.var "bits") (mcSummandOf 16 cstJ)))
             (SExpr.sum "j" (SExpr.var "bits") (mcSummandOf 16 cstB))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "bits"))
               (SExpr.sum "j" (SExpr.var "bits") (mcSummandOf 24 cstJ)))
             (SExpr.sum "j" (SExpr.var "bits") (mcSummandOf 24 cstB)))] := rfl

theorem mmInPlace_resource_is_not_empty : rMIP.resource ≠ [] := by
  rw [mmInPlace_resource_is_the_parse]; simp

/-- ★ the `clifford` line as a VALUE — `3·bits` plus BOTH sums, each at its own constant. -/
theorem v_mip (F : Nat) (c : Ctx) (B A NN AI : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hai : c.lookupVar "ainv" = ((AI : ℕ) : ℂ))
    (hpos : 0 < NN) (hleAI : AI ≤ NN) (hleN : NN ≤ 2^B)
    (hleA : ∀ j, (A * 2^j) % NN ≤ 2^B) (hnzA : ∀ j, (A * 2^j) % NN ≠ 0)
    (hleB : ∀ j, ((NN - AI) % NN * 2^j) % NN ≤ 2^B)
    (hnzB : ∀ j, ((NN - AI) % NN * 2^j) % NN ≠ 0) :
    SExpr.evalF mmD (F+2) c
        (SExpr.add
          (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "bits"))
            (SExpr.sum "j" (SExpr.var "bits") (mcSummandOf 16 cstJ)))
          (SExpr.sum "j" (SExpr.var "bits") (mcSummandOf 16 cstB)))
      = (((3*B + (∑ j ∈ Finset.range B, mmCliff B A NN j)
            + (∑ j ∈ Finset.range B, mmCliff B ((NN - AI) % NN) NN j) : Nat)) : ℂ) := by
  have hbd : toN (SExpr.evalF mmD (F+2) c (SExpr.var "bits")) = B :=
    valN_toN (valN_var _ _ _ _ _ hb)
  have hA : SExpr.evalF mmD (F+2) c (SExpr.sum "j" (SExpr.var "bits") (mcSummandOf 16 cstJ))
      = (((∑ j ∈ Finset.range B, mmCliff B A NN j : Nat)) : ℂ) := by
    rw [evalF_sum_nat mmD (F+2) c "j" _ _ B (fun j => mmCliff B A NN j) hbd
      (fun j _ => v_mcSummandOf F c B NN ((A * 2^j) % NN) j cstJ hb hn
        (v_cstJ (F+1) c A NN j ha hn hpos) hleN (hleA j) (hnzA j)), list_range_map_sum]
  have hB : SExpr.evalF mmD (F+2) c (SExpr.sum "j" (SExpr.var "bits") (mcSummandOf 16 cstB))
      = (((∑ j ∈ Finset.range B, mmCliff B ((NN - AI) % NN) NN j : Nat)) : ℂ) := by
    rw [evalF_sum_nat mmD (F+2) c "j" _ _ B
      (fun j => mmCliff B ((NN - AI) % NN) NN j) hbd
      (fun j _ => v_mcSummandOf F c B NN (((NN - AI) % NN * 2^j) % NN) j cstB hb hn
        (v_cstB (F+1) c NN AI j hn hai hleAI hpos) hleN (hleB j) (hnzB j)), list_range_map_sum]
  exact valN_add mmD (F+2) c _ _
    (3*B + (∑ j ∈ Finset.range B, mmCliff B A NN j)) _
    (valN_add mmD (F+2) c _ _ (3*B) _
      (valN_mul mmD (F+2) c _ _ 3 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb)) hA) hB

theorem mmInPlace_specCostOK (F : Nat) (c : Ctx) (B A NN AI : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hai : c.lookupVar "ainv" = ((AI : ℕ) : ℂ))
    (hpos : 0 < NN) (hleAI : AI ≤ NN) (hleN : NN ≤ 2^B)
    (hleA : ∀ j, (A * 2^j) % NN ≤ 2^B) (hnzA : ∀ j, (A * 2^j) % NN ≠ 0)
    (hleB : ∀ j, ((NN - AI) % NN * 2^j) % NN ≤ 2^B)
    (hnzB : ∀ j, ((NN - AI) % NN * 2^j) % NN ≠ 0) :
    specCostOK rMIP mmD (F+2) c
      { t := ∑ _j ∈ Finset.range B, (1+1) * (56*B),
        toff := ∑ _j ∈ Finset.range B, (1+1) * (8*B),
        cliff := 3*B + (∑ j ∈ Finset.range B, mmCliff B A NN j)
                   + (∑ j ∈ Finset.range B, mmCliff B ((NN - AI) % NN) NN j),
        rot := 0, meas := 0 } := by
  have hbd : toN (SExpr.evalF mmD (F+2) c (SExpr.var "bits")) = B :=
    valN_toN (valN_var _ _ _ _ _ hb)
  have hpair : ∀ j, SExpr.evalF mmD (F+2) (c.withVar "j" ((j : ℕ) : ℂ)) nzPair
      = (((1+1 : Nat)) : ℂ) := by
    intro j
    exact valN_add mmD (F+2) _ _ _ 1 1
      (v_nz_pos (F+1) _ cstJ _ (v_cstJ (F+1) c A NN j ha hn hpos) (hnzA j))
      (v_nz_pos (F+1) _ cstB _ (v_cstB (F+1) c NN AI j hn hai hleAI hpos) (hnzB j))
  have hlin : ∀ m : Nat, SExpr.evalF mmD (F+2) c
      (SExpr.sum "j" (SExpr.var "bits")
        (SExpr.mul nzPair (SExpr.mul (SExpr.lit m) (SExpr.var "bits"))))
      = (((∑ _j ∈ Finset.range B, (1+1) * (m*B) : Nat)) : ℂ) := by
    intro m
    refine Eq.trans (evalF_sum_nat mmD (F+2) c "j" _ _ B (fun _ => (1+1) * (m*B)) hbd
      (fun j _ => valN_mul mmD (F+2) _ _ _ (1+1) (m*B) (hpair j)
        (valN_mul mmD (F+2) _ _ _ m B (valN_lit _ _ _ _)
          (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hb))))) ?_
    rw [list_range_map_sum]
  intro key val hmem
  rw [mmInPlace_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := ∑ _j ∈ Finset.range B, (1+1) * (8*B)) (hlin 8)
  · exact toI_of_natCast_eq (m := ∑ _j ∈ Finset.range B, (1+1) * (56*B)) (hlin 56)
  · exact toI_of_natCast_eq
      (m := 3*B + (∑ j ∈ Finset.range B, mmCliff B A NN j)
              + (∑ j ∈ Finset.range B, mmCliff B ((NN - AI) % NN) NN j))
      (v_mip F c B A NN AI hb ha hn hai hpos hleAI hleN hleA hnzA hleB hnzB)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

/-! ### §5.4 ⚠⚠⚠ THE REGRESSION CONTROL — THE OLD NUMBER IS RE-REFUSED, AND STRUCTURALLY

★★★ A repair without a control is a different guess.  This one does not merely exhibit a point
where the old expression is wrong: it shows the old expression **cannot** be right, because it is
CONSTANT across two parameter points where the circuit is not.  No numeral edit could have fixed
it — the old line was not a function of the right things. -/

/-- the OLD `clifford` expression, as a function — one sum, a combined `nz`, no popcounts. -/
def oldCliff (B A NN AI : Nat) : Nat :=
  3*B + ∑ j ∈ Finset.range B,
    (((if (A * 2^j) % NN = 0 then 0 else 1) + (if ((NN-AI) % NN * 2^j) % NN = 0 then 0 else 1))
      * (16*B + 3))

/-- the REPAIRED `clifford`, as a function. -/
def newCliff (B A NN AI : Nat) : Nat :=
  3*B + (∑ j ∈ Finset.range B, mmCliff B A NN j)
      + (∑ j ∈ Finset.range B, mmCliff B ((NN - AI) % NN) NN j)

/-- ⚠⚠⚠ **THE OLD EXPRESSION IS BLIND WHERE THE CIRCUIT IS NOT.**  At `(bits,N,a,ainv) = (4,5,2,3)`
    and `(4,7,3,5)` it returns `548` BOTH times, while the repaired one — which is what
    `Circ.cost?` measures — returns `712` and `682`.  A row cannot be fixed by changing a numeral
    when its expression is constant on a set where the cost varies. -/
theorem old_clifford_is_blind :
    oldCliff 4 2 5 3 = oldCliff 4 3 7 5
      ∧ newCliff 4 2 5 3 = 712 ∧ newCliff 4 3 7 5 = 682
      ∧ newCliff 4 2 5 3 ≠ newCliff 4 3 7 5 := by decide

/-- ⚠ AND THE OLD NUMBER IS WRONG AT EVERY MEASURED POINT, not just the decisive pair.
    `(3,3,2,2)`, `(4,5,2,3)`, `(4,7,3,5)`, `(5,13,2,7)` — old `315/548/548/845`,
    circuit `405/712/682/1065`. -/
theorem old_clifford_is_wrong_everywhere :
    (oldCliff 3 2 3 2, newCliff 3 2 3 2) = (315, 405)
      ∧ (oldCliff 4 2 5 3, newCliff 4 2 5 3) = (548, 712)
      ∧ (oldCliff 4 3 7 5, newCliff 4 3 7 5) = (548, 682)
      ∧ (oldCliff 5 2 13 7, newCliff 5 2 13 7) = (845, 1065) := by decide

/-- ⚠⚠ AND THE COLUMN ITSELF REFUSES THE OLD NUMBER.  Not a comparison of two functions — the
    parsed block, at the repaired text, rejects a `Cost` carrying the old value. -/
theorem mmInPlace_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B A NN AI : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hai : c.lookupVar "ainv" = ((AI : ℕ) : ℂ))
    (hpos : 0 < NN) (hleAI : AI ≤ NN) (hleN : NN ≤ 2^B)
    (hleA : ∀ j, (A * 2^j) % NN ≤ 2^B) (hnzA : ∀ j, (A * 2^j) % NN ≠ 0)
    (hleB : ∀ j, ((NN - AI) % NN * 2^j) % NN ≤ 2^B)
    (hnzB : ∀ j, ((NN - AI) % NN * 2^j) % NN ≠ 0)
    (k : Cost)
    (hk : k.cliff ≠ 3*B + (∑ j ∈ Finset.range B, mmCliff B A NN j)
                      + (∑ j ∈ Finset.range B, mmCliff B ((NN - AI) % NN) NN j)) :
    ¬ specCostOK rMIP mmD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.add
        (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "bits"))
          (SExpr.sum "j" (SExpr.var "bits") (mcSummandOf 16 cstJ)))
        (SExpr.sum "j" (SExpr.var "bits") (mcSummandOf 16 cstB))) ∈ rMIP.resource := by
    rw [mmInPlace_resource_is_the_parse]; simp
  have h2 := h _ _ hmem
  rw [← toI_of_natCast_eq
        (m := 3*B + (∑ j ∈ Finset.range B, mmCliff B A NN j)
                + (∑ j ∈ Finset.range B, mmCliff B ((NN - AI) % NN) NN j))
        (v_mip F c B A NN AI hb ha hn hai hpos hleAI hleN hleA hnzA hleB hnzB)] at h2
  exact hk (by exact_mod_cast h2)

#print axioms v_mcSummandOf
#print axioms mmInPlace_specCostOK
#print axioms old_clifford_is_blind
#print axioms old_clifford_is_wrong_everywhere
#print axioms mmInPlace_refutes_a_wrong_clifford


/-! ## §6 ⚠ WHAT THIS FILE DOES **NOT** CLOSE

* ✅ ~~`mmConstGate`~~ — CLOSED in §4.  The handoff note that said it needed a `valN_*` rule that
  did not exist was WRONG: `BasisRail.valN_iteCmp_eq` is that rule.
  Its body is `for 0 ≤ j < bits: mmStep(bits, N, a, j)`, so the cost side is
  `CostCallLoop.cost_call_forRange_sum_env` at §3's lemma — the same shape as `ulMultiIteration`.
  ⚠ What it still needs is the SPEC side: the declared block multiplies each window by
  `nz((a·2^j) % N)`, where `nz(x) = if x = 0 then 0 else 1` is a `.prog` `define` carrying a
  CONDITIONAL.  No `valN_*` rule for that arm exists yet, and writing one is the row's whole cost.
  ★ Under the row's own `requires (∀ w < bits . 0 < (a·2^w) % N)` every factor is `1`, so the
  answer is the plain Σ — the `nz` is there to keep the line true when a window vanishes.
  ⚠ MEASURED: at `(bits, N, a) = (4, 5, 3)` the four windows carry constants `3, 1, 2, 4` and cost
  `89 + 89 + 87 + 85 = 350`; `Circ.cost?` reports `(896, 128, 350)`. It AGREES.

* **`mmInPlace`** — REFUTED, and re-confirmed: `toffoli`/`t` match but `clifford` is short by
  `90/134/232/330` at `bits = 3/4/5/6`. The gap is localised —
  `cliff = cliff(mmConstGate(bits,N,a)) + cliff(mmConstGate(bits,N,(N−ainv)%N)) + 3·bits` — and the
  two halves use DIFFERENT constants, so one shared popcount term cannot serve both. Repairing it
  is a `.prog` edit and must carry a control that re-refuses the old number. -/

end FormalRV.QParamSpec.CorpusArithResourceModMultStep
