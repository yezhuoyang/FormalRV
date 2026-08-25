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

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.CorpusRail

namespace FormalRV.QParamSpec.CorpusArithResourceModMultStep

open FormalRV.QParamSpec.CorpusArithResource (cucG)
open FormalRV.QParamSpec.CorpusArithResourceCuccaro (popcBody popc_value_gen)
open FormalRV.QParamSpec.CorpusArithResourceCuccaroChain
  (ccCondAdd_cost ccCompareConst_cost ccCondSub_cost ccCtrlCompareConst_cost)
open FormalRV.QParamSpec.Grover (popcN cost_seq cost_add_eq)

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
      simpa [GPred.eval, GExpr.eval] using hnz) _ _]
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
    env (by simpa [GExpr.eval] using hnz)
  simpa [GExpr.eval] using h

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


/-! ## §4 ⚠ WHAT THIS FILE DOES **NOT** CLOSE

* **`mmConstGate`** — ORDINARY WORK, and the ONLY ordinary row left in `FormalRV/Arithmetic/`.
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
