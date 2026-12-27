import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.OnePrime.Ledger

/-!
# Gidney2025 resource proof: `gOnePrime`, the weld

The callee ledgers carry every algebraic fact needed (`t = 7·toff`, `rot = 0`), joined by four
one-line bridges (`l2Total_t_eq`, ...). The parsed `resource` line and its context (`gCtxOP`), the
three lines evaluated there at `specCostOK`'s fuel (`toffOnePrime_evalF`, `measOnePrime_evalF`,
`cliffOnePrime_evalF`), the block holding of the ledger (`gOnePrime_R_count_parsed`), the column
welded (`gOnePrime_R_count_parsed_holds`), and the controls (`gOnePrime_column_is_satisfiable`,
`gOnePrime_unelaborated_call_refuses_to_price`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)

/-! ### §31e `gOnePrime` — the twenty-third column, welded

The six callee ledgers already carry every algebraic fact this section needs.  `t = 7·toff` and
`rot = 0` come from `l1Total_t_eq`/`l1Total_rot_eq` (§21), `l2_t_is_seven_toff`/`l2_rot_zero` and
`u2_t_is_seven_toff`/`u2_rot_zero` (§16), `l3Total_t`/`l3Total_rot` (§23), `l4Total_t_eq`/
`l4Total_rot_eq` (§28) and `u3Total_t_eq`/`u3Total_rot_eq` (§30) — six sections, twelve lemmas,
none of them re-derived here. -/

/-! Four one-line bridges.  §16's four are stated about the raw `Finset.sum`; `l2Total`/`u2Total`
are structure literals whose projections reduce to exactly those sums, so each bridge is the
original term at a definitionally equal type — `rw` needs the syntactic form, `:=` does not. -/

theorem l2Total_t_eq (D cl md : Nat) :
    (l2Total D cl md).t = 7 * (l2Total D cl md).toff := l2_t_is_seven_toff D cl md

theorem u2Total_t_eq (D cl md : Nat) :
    (u2Total D cl md).t = 7 * (u2Total D cl md).toff := u2_t_is_seven_toff D cl md

theorem l2Total_rot_eq (D cl md : Nat) : (l2Total D cl md).rot = 0 := l2_rot_zero D cl md

theorem u2Total_rot_eq (D cl md : Nat) : (u2Total D cl md).rot = 0 := u2_rot_zero D cl md

/-- `t` is seven Toffolis on every one of the six, so it is seven on the sum. -/
theorem onePrimeCost_t_eq (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat) :
    (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       pm1v pmodv t1v t3cv t3bv t4v tanf tbar).t
      = 7 * (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
               pm1v pmodv t1v t3cv t3bv t4v tanf tbar).toff := by
  simp only [onePrimeCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]
  rw [l1Total_t_eq, l2Total_t_eq, l3Total_t, l4Total_t_eq, u3Total_t_eq, u2Total_t_eq]
  ring

/-- And `rot` is zero on every one of the six.  The vents are phase-only CZs, not rotations —
    a `rot` key that was not identically `0` here would mean the vent ledger had leaked into the
    rotation column. -/
theorem onePrimeCost_rot_eq (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat) :
    (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       pm1v pmodv t1v t3cv t3bv t4v tanf tbar).rot = 0 := by
  simp only [onePrimeCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]
  rw [l1Total_rot_eq, l2Total_rot_eq, l3Total_rot, l4Total_rot_eq, u3Total_rot_eq,
      u2Total_rot_eq]

/-! #### §31e-i The parsed `resource` line, and the context it is read in -/

qparmspec_def gOnePrimeReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gOnePrime"

/-- Pinned off the parse, `rfl`, so a drifting `.prog` moves this line rather than quietly
    certifying a stale one. -/
theorem gOnePrime_resource_is_the_parse :
    gOnePrimeReq.resource =
      [ (ResKey.toffoli, .app "toffOnePrime" [.var "i"])
      , (ResKey.t, .mul (.lit 7) (.app "toffOnePrime" [.var "i"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measOnePrime" [.var "i"])
      , (ResKey.clifford, .app "cliffOnePrime" [.var "i"]) ] := rfl

/-- Twenty variables and two array channels — every name the three `OnePrime` lines reach for,
    and nothing else.  `i` is among them and is live: `cliffOnePrime` reads it seven times (four
    `pAt(i)` and three `i*primeStride + off…` cube offsets), which is what makes this the first
    column in the file whose `clifford` key varies with the loop index. -/
noncomputable def gCtxOP (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [ ("i", iv), ("W1", W1v), ("w1", w1v), ("m", mv), ("D", Dv), ("cl", clv)
      , ("w3", w3v), ("W3a", W3av), ("W3b", W3bv), ("ell", eLv + 1), ("w4", w4v)
      , ("W4", W4v), ("f", eFv + 1), ("trunc", trv), ("primeStride", psv)
      , ("offL1", o1v), ("offL3a", o3av), ("offL3b", o3bv), ("offL3c", o3cv)
      , ("offL4", o4v) ] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ))
            , ("Pmod", fun j => ((pAtN j : ℕ) : ℂ)) ] }

theorem gCtxOP_vars (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("i", ((iv : ℕ) : ℂ)), ("W1", ((W1v : ℕ) : ℂ))
      , ("w1", ((w1v : ℕ) : ℂ)), ("m", ((mv : ℕ) : ℂ)), ("D", ((Dv : ℕ) : ℂ))
      , ("cl", ((clv : ℕ) : ℂ)), ("w3", ((w3v : ℕ) : ℂ)), ("W3a", ((W3av : ℕ) : ℂ))
      , ("W3b", ((W3bv : ℕ) : ℂ)), ("ell", (((eLv + 1 : ℕ)) : ℂ)), ("w4", ((w4v : ℕ) : ℂ))
      , ("W4", ((W4v : ℕ) : ℂ)), ("f", (((eFv + 1 : ℕ)) : ℂ)), ("trunc", ((trv : ℕ) : ℂ))
      , ("primeStride", ((psv : ℕ) : ℂ)), ("offL1", ((o1v : ℕ) : ℂ))
      , ("offL3a", ((o3av : ℕ) : ℂ)), ("offL3b", ((o3bv : ℕ) : ℂ))
      , ("offL3c", ((o3cv : ℕ) : ℂ)), ("offL4", ((o4v : ℕ) : ℂ)) ] := rfl

theorem gCtxOP_arrs (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxOP]

/-- The cost context carries the fixture instance's prime table as `Pmod`. -/
theorem gCtxOP_pmod (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).lookupArr "Pmod" j = ((pAtN j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxOP]

/-! #### §31e-ii The three lines, evaluated at `gCtxOP` and at `specCostOK`'s own fuel `64`

The fuel is not a choice here.  `specCostOK … 64 …` fixes it, so each wrapper instantiates its
`Ctx`-general `*_app_value` at exactly the `F` that makes `F + k = 64`: `59 + 5` for `toff` and
`meas`, `57 + 7` for `clifford` (which is two peels deeper — `cliffOnePrime` reaches through
`pAt`). -/

theorem toffOnePrime_evalF (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD1 : 1 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs 64
        (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "toffOnePrime" [.var "i"])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
             (iv * psv + o4v) tanf tbar).toff : ℕ) : ℂ) :=
  toffOnePrime_app_value 59 _ _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
    (iv * psv + o4v) tanf tbar
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) hD1 hcl2 hclD hWa

theorem measOnePrime_evalF (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD1 : 1 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs 64
        (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "measOnePrime" [.var "i"])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
             (iv * psv + o4v) tanf tbar).meas : ℕ) : ℂ) :=
  measOnePrime_app_value 59 _ _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
    (iv * psv + o4v) tanf tbar
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) hD1 hcl2 hclD hWa

set_option maxHeartbeats 1000000 in
/-- **The only line that reads the prime, and it reads it as `pAt(i)` — never as `Pmod[i]`.**
    The two array reads live on the circuit side; `hpm1`/`hpmod` below are supplied as `rfl`
    against `pAtN iv`, which is `gOnePrime`'s own `requires` conjuncts 4 and 5 discharged at the
    Lean mirror of the `pAt` `define` rather than assumed. -/
theorem cliffOnePrime_evalF (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hmdlt : pAtN iv - 1 < 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SExpr.evalF gDefs 64
        (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "cliffOnePrime" [.var "i"])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
             (iv * psv + o4v) tanf tbar).cliff : ℕ) : ℂ) :=
  cliffOnePrime_app_value 57 _ _ iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v (pAtN iv - 1) (pAtN iv) tanf tbar
    (fun j => (gCtxOP_arrs dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3av o3bv o3cv o4v tanf tbar j).1)
    (fun j => (gCtxOP_arrs dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3av o3bv o3cv o4v tanf tbar j).2)
    (by rw [evalF_var_any]; simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars])
    pAtN (gCtxOP_pmod dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar) (pAtN_ge_two iv)
    rfl rfl hD2 hm2 hcl2 hclD hmdlt hWa hWb

/-! #### §31e-iii The block holds of the ledger -/

/-- Five keys, all five `specCostOK`-constrained.

**The seven hypotheses are the block's own `requires`, written out** — and one of them,
`hmdlt`, is conjunct 2 (`pAt(i) - 1 < 2^cl`) with `pAtN` in place of the `define`.  Saying "no
hypothesis" would be false; `gOnePrime_column_is_satisfiable` evaluates all seven, and the other
seventeen conjuncts of the block, numerically at the witness.

`hm2` (`W1*w1 < m + w1`) is not in `spec gOnePrime`'s own `requires` — it is in `spec gLoop1`'s
and in `spec gApproxModexp`'s, and `cliffL1` needs it to keep `min(w1, m − j·w1)` from clamping.
It is carried here as a hypothesis rather than smuggled in, and it holds at the witness
(`1·2 = 2 < 2 + 2`). -/
theorem gOnePrime_R_count_parsed (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hmdlt : pAtN iv - 1 < 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    specCostOK gOnePrimeReq gDefs 64
      (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v tanf tbar)
      (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
         (iv * psv + o4v) tanf tbar) := by
  intro key val hmem
  rw [gOnePrime_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff := toffOnePrime_evalF dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v tanf tbar (le_trans (by norm_num) hD2) hcl2 hclD hWa
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    exact congrArg _ (onePrimeCost_t_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · refine toI_of_natCast_eq ?_
    rw [evalF_lit_any]
    exact congrArg _ (onePrimeCost_rot_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · exact toI_of_natCast_eq
      (measOnePrime_evalF dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3av o3bv o3cv o4v tanf tbar (le_trans (by norm_num) hD2) hcl2 hclD hWa)
  · exact toI_of_natCast_eq
      (cliffOnePrime_evalF dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hm2 hcl2 hclD hmdlt hWa hWb)

/-! #### §31e-iv `gOnePrime` — the column, welded -/

set_option maxHeartbeats 1000000 in
/-- **`gOnePrime`'s column holds** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    elaborated call, at abstract widths, against a real `Tanf` and a real `Tbar`, over six welded
    callees.

**The two array reads are the joint.**  The circuit reads `Pm1[i]` and `Pmod[i]` out of `aenv`;
the `resource` line reads `pAt(i)`.  `hpm1`/`hpmod` below are exactly `spec gOnePrime`'s `requires`
conjuncts 5 and 4, and they are the only thing that makes the two sides the same number.  Drop
them and this theorem is unprovable — not harder, unprovable.

Faithfulness: `clifford`, `t` and `meas` are internal consistency only.  Gidney 2025 publishes
Toffolis and qubits, and no Clifford, T or measurement column exists in the paper. -/
theorem gOnePrime_R_count_parsed_holds
    (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
     psv o1v o3av o3bv o3cv o4v cbv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hW1 : (GExpr.var "W1").eval env aenv = W1v)
    (hw1 : (GExpr.var "w1").eval env aenv = w1v)
    (hmv : (GExpr.var "m").eval env aenv = mv)
    (hDv : (GExpr.var "D").eval env aenv = Dv)
    (hcl : (GExpr.var "cl").eval env aenv = clv)
    (hw3 : (GExpr.var "w3").eval env aenv = w3v)
    (hWA : (GExpr.var "W3a").eval env aenv = W3av)
    (hWB : (GExpr.var "W3b").eval env aenv = W3bv)
    (hell : (GExpr.var "ell").eval env aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval env aenv = w4v)
    (hW4 : (GExpr.var "W4").eval env aenv = W4v)
    (hfv : (GExpr.var "f").eval env aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval env aenv = trv)
    (hps : (GExpr.var "primeStride").eval env aenv = psv)
    (ho1 : (GExpr.var "offL1").eval env aenv = o1v)
    (ho3b : (GExpr.var "offL3b").eval env aenv = o3bv)
    (ho3c : (GExpr.var "offL3c").eval env aenv = o3cv)
    (ho4 : (GExpr.var "offL4").eval env aenv = o4v)
    (hpm1 : (GExpr.idx "Pm1" (.lit iv)).eval env aenv = pAtN iv - 1)
    (hpmod : (GExpr.idx "Pmod" (.lit iv)).eval env aenv = pAtN iv)
    (hw1p : 1 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v)
    (hm2 : W1v * w1v < mv + w1v) (hclD : clv ≤ Dv) (hmdlt : pAtN iv - 1 < 2 ^ clv)
    (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) (hf1 : 1 ≤ off) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 57) env
        (Circ.call "gOnePrime" [.lit iv, .lit cbv] mm))
      gOnePrimeReq gDefs 64
      (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v tanf tbar) :=
  Meaning.SpecCost.intro
    (gOnePrime_elab_cost env env off (.lit iv) (.lit cbv) mm hm
      W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
      (iv * psv + o4v) tanf tbar hanf hbar hW1 hw1 hmv hDv hcl hw3 hWA hWB hell hw4 hW4 hfv htr
      hpm1 hpmod
      (by rw [show (GExpr.add (GExpr.mul (GExpr.lit iv) (GExpr.var "primeStride"))
                  (GExpr.var "offL1")).eval env aenv
                = iv * (GExpr.var "primeStride").eval env aenv
                    + (GExpr.var "offL1").eval env aenv from rfl, hps, ho1])
      (by rw [show (GExpr.add (GExpr.mul (GExpr.lit iv) (GExpr.var "primeStride"))
                  (GExpr.var "offL3c")).eval env aenv
                = iv * (GExpr.var "primeStride").eval env aenv
                    + (GExpr.var "offL3c").eval env aenv from rfl, hps, ho3c])
      (by rw [show (GExpr.add (GExpr.mul (GExpr.lit iv) (GExpr.var "primeStride"))
                  (GExpr.var "offL3b")).eval env aenv
                = iv * (GExpr.var "primeStride").eval env aenv
                    + (GExpr.var "offL3b").eval env aenv from rfl, hps, ho3b])
      (by rw [show (GExpr.add (GExpr.mul (GExpr.lit iv) (GExpr.var "primeStride"))
                  (GExpr.var "offL4")).eval env aenv
                = iv * (GExpr.var "primeStride").eval env aenv
                    + (GExpr.var "offL4").eval env aenv from rfl, hps, ho4])
      hw1p hD2 hcl2 hw3p hw4p hf1)
    (gOnePrime_R_count_parsed dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hm2 hcl2 hclD hmdlt hWa hWb)

/-! #### §31e-v The controls, and the one that could not come from the pre-flight -/

/-- The witness environment, named once.  `primeStride` and the four `off…` are given distinct
    values on purpose: three of them index `Tanf`/`Tbar` cubes in `cliffOnePrime`, and equal
    offsets would make three different table windows coincide. -/
def gOPEnv : VarEnv :=
  [ ("W1", 1), ("w1", 2), ("m", 2), ("D", 17), ("cl", 16)
  , ("w3", 2), ("W3a", 8), ("W3b", 8), ("ell", 16), ("w4", 2), ("W4", 1), ("f", 2)
  , ("trunc", 4), ("primeStride", 8192)
  , ("offL1", 0), ("offL3a", 1024), ("offL3b", 2048), ("offL3c", 3072), ("offL4", 4096) ]

/-- Four array channels, not two.  `Tanf`/`Tbar` are the tables; `Pmod`/`Pm1` are the RNS prime
    and its predecessor, and they carry `pAt(0) = 35597` — a five-digit value that
    `ProbeSpecPreflight.arrFn` (`fun j => (7j + 3 + 5k) % 8`, range `[0,8)`) cannot produce.  That
    is the whole reason the pre-flight discards this block at every one of its 12000 points. -/
def gOPArr : ArrEnv :=
  [ ("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)
  , ("Pmod", fun _ => 35597), ("Pm1", fun _ => 35596) ]

/-- **Anti-vacuity, at a point where `spec gOnePrime`'s `requires` is true — and the point
    could not be found by the pre-flight.**

`ProbeSpecPreflight --only gOnePrime` reports `12000 tried / 12000 DISCARDED`, refused most often
by `pAt(i)−1 < 2^cl` (7810×), `pAt(i) ≤ 2^ell` (2910×) and **`Pmod[i] = pAt(i)` (1280×)**.  The
third is not a search-budget problem: `arrFn` produces values in `[0,8)` and `pAt(i)` is one of six
five-digit primes.  So this witness was built by hand and checked by
`scripts/checks/ProbeG25OnePrimeAdmissible.py`, which evaluates every conjunct at

    i = 0   D = 17   cl = 16   ell = 16   w3 = 2   W3a = 8   W3b = 8
    w1 = 2  W1 = 1   m = 2     w4 = 2     W4 = 1   f = 2
    expBase 0  dlogBase 2  accBase 59  resBase 71  helpBase 125  addrBase 179
    ppBase 187  top 203  cb 0  recBase 13622  recTop 13672  dim 13672

and reports **24 of 24 conjuncts true — verdict admissible**, with both `∀`-conjuncts run over
their full `(pAt(0)−1)·2^(D−cl) = 71192` points, not a window.

**`spec gOnePrime` has no binder prefix** — no `∀ y < 2^W .`, no `∀ u < 2 .`; the block opens
straight into `requires`.  That is checked here and not assumed, because a peer lost a column to a
witness that met every conjunct under the wrong prefix.

**`D = 17 > cl = 16` and `W3a = 8 > 2` are the point, not rounding.**  At `D = cl` the `gLoop2`
and `gUnloop2` columns run `for u < D − cl = 0` — zero trips — and two of the six callees would be
exercised by nothing.  At `W3a = 2` the `gLoop3` and `gUnloop3` round loops are both empty and two
more would be.  Every conjunct would still hold and the witness would test a third of the gadget.

**And the checker was verified before its green was believed.**  `--controls` runs four
perturbed transcriptions; all four go red.  One of them (`pyLoop2 := identity`) is silent at a
4000-point window and fires only at `x0 = 65536 = 2^(W3a·w3)` — a control window shorter than the
property's own modulus proves nothing. -/
theorem gOnePrime_column_is_satisfiable :
    SpecCost gOPEnv gOPArr
      (elabAt gGadgets gOPArr (1 + 57) gOPEnv
        (Circ.call "gOnePrime" [.lit 0, .lit 0] MapExpr.idM))
      gOnePrimeReq gDefs 64
      (gCtxOP 13672 0 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 1024 2048 3072 4096
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gOnePrime_R_count_parsed_holds 13672 0 1 2 2 17 16 2 8 8 15 2 1 1 4
    8192 0 1024 2048 3072 4096 0
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) gOPEnv 1 gOPArr MapExpr.idM rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by rfl) (by rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [pAtN]) (by norm_num) (by norm_num)
    (by norm_num)

/-- **The elaborated call is the only thing that prices.**  `Circ.cost?` is `none` on a
    surviving `.call`, so the `∃` in `SpecCost` is load-bearing: a `∀`-shaped wrapper would be
    satisfied by a program that refuses to price.  Checked on this column's own subject term. -/
theorem gOnePrime_unelaborated_call_refuses_to_price (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv (Circ.call "gOnePrime" [.lit 0, .lit 0] MapExpr.idM) = none :=
  rfl

#print axioms gOnePrime_defines
#print axioms pAt_app_value
#print axioms toffL2_app_value
#print axioms toffU2_app_value
#print axioms cliffL2_app_value
#print axioms cliffU2_app_value
#print axioms toffL3_app_value
#print axioms measL3_app_value
#print axioms cliffL3_app_value
#print axioms toffU3_app_value
#print axioms measU3_app_value
#print axioms cliffU3_app_value
#print axioms elab_call_lit_args
#print axioms gLoop3_elab_cost_gen
#print axioms gUnloop3_elab_cost_gen
#print axioms gOnePrime_elab_cost
#print axioms toffOnePrime_app_value
#print axioms measOnePrime_app_value
#print axioms cliffOnePrime_app_value
#print axioms onePrimeCost_t_eq
#print axioms onePrimeCost_rot_eq
#print axioms gOnePrime_resource_is_the_parse
#print axioms toffOnePrime_evalF
#print axioms measOnePrime_evalF
#print axioms cliffOnePrime_evalF
#print axioms gOnePrime_R_count_parsed
#print axioms gOnePrime_R_count_parsed_holds
#print axioms gOnePrime_column_is_satisfiable
#print axioms gOnePrime_unelaborated_call_refuses_to_price

end FormalRV.Audit.Gidney2025.ResourceProof
