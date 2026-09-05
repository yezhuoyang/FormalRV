/-
  FormalRV.Examples.DJ.Resource — ★★★★★

  **`10_DJ.prog`'s `dj` — the resource column for the corpus's first whole PROGRAM.**

  `dj` is six statements: an `H` layer, `X`, `H`, the oracle, a second `H` layer, and a
  measure-and-correct loop.  Its `clifford` is `3*n + 2 + popCountBelow(n, a)` and every term of
  that is a different shape, which is what makes the row worth stating:

  * `3*n` is THREE loops of `n` — two `H` layers and the `X` inside the `when`;
  * `+2` is the lone `X(n)` and `H(n)`;
  * `+ popCountBelow(n, a)` is the ORACLE, whose own row costs the POPCOUNT of `a`, not `n`.

  ⚠ A row that read the oracle as `n` CXs would be right exactly at `a = 2^n − 1`, which is the
  coincidence `93_PauliCond` shipped for two sessions.  The control below is chosen off it.

  ⚠⚠ `prog_env` BINDS GADGETS ONLY — a `program` block's circuit comes from `prog_def`, and
  `djProgC` is that.  The `dj` row was recorded as open for exactly as long as nobody wrote the
  `prog_def` line.

  ⚠⚠⚠ THE MEASUREMENT SLOT IS NOT WHAT THE TEXT SAYS.  `measure i ↦ c[i]` parses to
  `Circ.measure (var "i") (add (add (var "n") (lit 1)) (var "i"))` — the classical base (`q: n+1`)
  is ADDED by the loader.  The same thing happens in `30_MeasAdder.prog`, where a recorded finding
  about an "unsatisfiable `requires`" turned out to be an artefact of reading the text instead of
  the parse.  Nothing here depends on the slot's value (a measurement costs `meas := 1` wherever it
  records), but the pin below states it so the next reader does not have to rediscover it.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Examples.Primer.Resource
open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.Examples.DJ.Resource

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCostAlgebra (popcN cost_seq cost_add_eq cost_unrollAsc_const)
open FormalRV.Examples.Primer.Resource
  (pG djOracleHas djOracle_cost_at popCountBelow_app_eval_gen)

/-! ## §1 THE FILE, AS A PARSE -/

prog_env djG from "FormalRV/Examples/DJ/10_DJ.prog"
prog_def djC from "FormalRV/Examples/DJ/10_DJ.prog"
qparmspec_defs djD from "FormalRV/Examples/DJ/10_DJ.prog"
qparmspec_def rdj from "FormalRV/Examples/DJ/10_DJ.prog" for "dj"

/-- ★★ THE CROSSING — `10_DJ.prog` `use`s `01_primer.prog`, and this is the whole dependency. -/
theorem djG_has_djOracle : djOracleHas djG := rfl

/-- ⚠⚠⚠ **THE PARSE, PINNED — INCLUDING THE MEASUREMENT SLOT.**  The text writes `c[i]`; the
    circuit carries `n + 1 + i`. -/
theorem djC_is_the_parse :
    djC = Circ.seq (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "n") (Circ.H (GExpr.var "i")))
      (Circ.seq (Circ.X (GExpr.var "n"))
        (Circ.seq (Circ.H (GExpr.var "n"))
          (Circ.seq (Circ.call "djOracle" [GExpr.var "n", GExpr.var "a"] MapExpr.idM)
            (Circ.seq (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "n") (Circ.H (GExpr.var "i")))
              (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "n")
                (Circ.seq
                  (Circ.measure (GExpr.var "i")
                    (GExpr.add (GExpr.add (GExpr.var "n") (GExpr.lit 1)) (GExpr.var "i")))
                  (Circ.cif (GExpr.add (GExpr.add (GExpr.var "n") (GExpr.lit 1)) (GExpr.var "i"))
                    (Circ.X (GExpr.var "i"))))))))) := rfl

theorem rdj_parse :
    rdj.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford,
           SExpr.add (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 2))
             (SExpr.app "popCountBelow" [SExpr.var "n", SExpr.var "a"])),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.var "n"),
         (ResKey.depth, SExpr.app "djDepth" [SExpr.var "n", SExpr.var "a"]),
         (ResKey.width, SExpr.add (SExpr.var "n") (SExpr.lit 1)),
         (ResKey.ops,
           SExpr.add (SExpr.add (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 2))
             (SExpr.app "popCountBelow" [SExpr.var "n", SExpr.var "a"])),
         (ResKey.qubits, SExpr.add (SExpr.var "n") (SExpr.lit 1))] := rfl

theorem rdj_resource_is_not_empty : rdj.resource ≠ [] := by rw [rdj_parse]; simp

/-! ## §2 ★★★★★★ THE PROGRAM'S PRICE

⚠ THE FUEL IS `F + 9` AND EVERY UNIT IS SPENT: six right-nested statements put the last two at
`F + 4`, the measure-and-correct cell at `F + 3`, its `measure`/`cif` at `F + 2`, and the `X` INSIDE
the `when` at `F + 1`.  At `F + 8` that `X` lands on a symbolic `F` where `elabAt` is STUCK, and the
failure reads as a `rfl` mismatch on a primitive rather than as a wrong number. -/

theorem dj_cost (F N A : Nat) (env : List (String × Nat)) :
    Circ.cost? (("n", N) :: ("a", A) :: env) []
        (FormalRV.QParam.elabAt djG [] (F + 9) (("n", N) :: ("a", A) :: env) djC)
      = some { t := 0, toff := 0, cliff := 3*N + 2 + popcN A N, rot := 0, meas := N } := by
  set e : List (String × Nat) := ("n", N) :: ("a", A) :: env with he
  have hH1 : (FormalRV.QParam.unrollAsc
      (fun k => FormalRV.QParam.elabAt djG [] (F+7) (("i", 0+k) :: e)
        (Circ.H (GExpr.var "i"))) (N - 0)).costN? 0 e []
      = some ({ cliff := N } : Cost) := by
    rw [cost_unrollAsc_const e [] 0 ({ cliff := 1 } : Cost) (fun _ => rfl) (N - 0)]
    simp
  have hH2 : (FormalRV.QParam.unrollAsc
      (fun k => FormalRV.QParam.elabAt djG [] (F+3) (("i", 0+k) :: e)
        (Circ.H (GExpr.var "i"))) (N - 0)).costN? 0 e []
      = some ({ cliff := N } : Cost) := by
    rw [cost_unrollAsc_const e [] 0 ({ cliff := 1 } : Cost) (fun _ => rfl) (N - 0)]
    simp
  -- ★ the measure-and-correct cell is CONSTANT in `k`: one record and one `X`, wherever they land.
  have hMC : (FormalRV.QParam.unrollAsc
      (fun k => FormalRV.QParam.elabAt djG [] (F+3) (("i", 0+k) :: e)
        (Circ.seq
          (Circ.measure (GExpr.var "i")
            (GExpr.add (GExpr.add (GExpr.lit N) (GExpr.lit 1)) (GExpr.var "i")))
          (Circ.cif (GExpr.add (GExpr.add (GExpr.lit N) (GExpr.lit 1)) (GExpr.var "i"))
            (Circ.X (GExpr.var "i"))))) (N - 0)).costN? 0 e []
      = some ({ cliff := N, meas := N } : Cost) := by
    rw [cost_unrollAsc_const e [] 0 ({ cliff := 1, meas := 1 } : Cost) (fun _ => rfl) (N - 0)]
    simp
  have hOr := djOracle_cost_at djG djG_has_djOracle (F+1) N A e
  have hX : Circ.cost? e [] (Circ.X (GExpr.lit N)) = some ({ cliff := 1 } : Cost) := rfl
  have hHn : Circ.cost? e [] (Circ.H (GExpr.lit N)) = some ({ cliff := 1 } : Cost) := rfl
  -- ⚠ the SHAPE is pinned as a `Circ` equation, not inside the `costN?` goal: a `show` that
  --   carries the whole six-statement chain AND its `.costN?` tail mis-nests by one paren and the
  --   error reads as "a placeholder cannot be used where a function is expected".
  have hshape : FormalRV.QParam.elabAt djG [] (F + 9) e djC
      = ((FormalRV.QParam.unrollAsc
            (fun k => FormalRV.QParam.elabAt djG [] (F+7) (("i", 0+k) :: e)
              (Circ.H (GExpr.var "i"))) (N - 0))
         ⨾ ((Circ.X (GExpr.lit N))
         ⨾ ((Circ.H (GExpr.lit N))
         ⨾ ((FormalRV.QParam.elabAt djG [] (F+5) e
              (Circ.call "djOracle" [GExpr.lit N, GExpr.lit A] MapExpr.idM))
         ⨾ ((FormalRV.QParam.unrollAsc
               (fun k => FormalRV.QParam.elabAt djG [] (F+3) (("i", 0+k) :: e)
                 (Circ.H (GExpr.var "i"))) (N - 0))
         ⨾ (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt djG [] (F+3) (("i", 0+k) :: e)
                ((Circ.measure (GExpr.var "i")
                    (GExpr.add (GExpr.add (GExpr.lit N) (GExpr.lit 1)) (GExpr.var "i")))
                 ⨾ (Circ.cif
                      (GExpr.add (GExpr.add (GExpr.lit N) (GExpr.lit 1)) (GExpr.var "i"))
                      (Circ.X (GExpr.var "i"))))) (N - 0))))))) := rfl
  rw [hshape]
  refine Eq.trans
    (cost_seq hH1 (cost_seq hX (cost_seq hHn (cost_seq hOr (cost_seq hH2 hMC))))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  try and_intros
  all_goals (first | trivial | omega)

/-! ## §3 THE COLUMN -/

theorem dj_specCostOK (F : Nat) (c : Ctx) (N A : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ)) :
    specCostOK rdj djD (F + 2) c
      { t := 0, toff := 0, cliff := 3*N + 2 + popcN A N, rot := 0, meas := N } := by
  intro key val hmem
  rw [rdj_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 3*N + 2 + popcN A N)
      (valN_add djD (F+2) c _ _ (3*N + 2) (popcN A N)
        (valN_add djD (F+2) c _ _ (3*N) 2
          (valN_mul djD (F+2) c _ _ 3 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
          (valN_lit _ _ _ _))
        (popCountBelow_app_eval_gen djD rfl rfl F c (SExpr.var "n") (SExpr.var "a") N A
          (by rw [evalF_var_any]; exact hn) (by rw [evalF_var_any]; exact ha)))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)
  · trivial   -- ⚠ `depth` is NOT a `specCostOK` key — and it is the only key mentioning `djDepth`
  · trivial   -- width
  · trivial   -- ops
  · trivial   -- qubits

theorem dj_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N A : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((A : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ 3*N + 2 + popcN A N) :
    ¬ specCostOK rdj djD (F + 2) c k := by
  intro h
  have hcol := dj_specCostOK F c N A hn ha
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 2))
        (SExpr.app "popCountBelow" [SExpr.var "n", SExpr.var "a"])) ∈ rdj.resource := by
    rw [rdj_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hcol _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

/-- ⚠⚠ INHABITED, AND OFF THE COINCIDENCE.  At `n = 5, a = 21` the row is `3·5 + 2 + 3 = 20`; a
    reading that priced the oracle at the WIDTH would say `22`, and the row refuses it.
    ★ At `a = 2^n − 1` the two agree — `popcN 31 5 = 5` — which is exactly why the control is not
    taken there. -/
theorem dj_refutes_the_width_oracle (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((5 : ℕ) : ℂ)) (ha : c.lookupVar "a" = ((21 : ℕ) : ℂ)) :
    ¬ specCostOK rdj djD (F + 2) c { cliff := 22 } :=
  dj_refutes_a_wrong_clifford F c 5 21 hn ha { cliff := 22 } (by decide)

theorem dj_width_oracle_is_right_at_all_bits_set : 3*5 + 2 + popcN 31 5 = 22 := by decide

#print axioms djC_is_the_parse
#print axioms dj_cost
#print axioms dj_specCostOK
#print axioms dj_refutes_a_wrong_clifford

end FormalRV.Examples.DJ.Resource
