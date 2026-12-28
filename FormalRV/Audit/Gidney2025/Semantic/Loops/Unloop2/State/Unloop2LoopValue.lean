import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.State.Loop2LoopValue

/-!
# Recursive pyUnloop2At as the unloop2StepNat fold

This module shows that the program's recursive `pyUnloop2At` evaluates to the `unloop2StepNat` fold,
as the mirror of `Loop2LoopValue`. `gPyUnloop2At_lookup` and `gPyUnloop2_lookup` pin the parsed
defines, `gPyUnloop2At_value` shows that `pyUnloop2At(k, D, cl, md, x0)` is the `k`-prefix of the
fold, and `gPyUnloop2_value` that `pyUnloop2(D, cl, md, x0)` is the full `D-cl`-trip fold, at index
`cl+t` on trip `t`.

## Side conditions and fuel

The forward proof needs `clv + kv ≤ Dv` to keep `gLoop2Step_value`'s own `cl ≤ n` alive at every
level, because its index descends towards `cl`. Here the index ascends from `cl`, so `cl ≤ cl + t`
is trivial and the statements carry no side condition. The fuel is the same `2*k + F + 5`:
`pyUnloop2At` is a recursive `define`, costing two per level on top of `unloop2Step`'s four. Past
the fuel `evalF`'s `.app` arm returns `0` and the clause is a different, silently satisfiable claim.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Unloop2LoopValue

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.Loop2Arith (unloop2StepNat gUnloop2Step_value)

/-! ## §1 The parse, pinned

Read off the parse.  The source writes two equations; the parser folds them into one body guarded
by `iteCmp .eq k 0`, with the recursive argument spelled `k - 1` and the index `clW + (k - 1)`. -/

theorem gPyUnloop2At_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "pyUnloop2At") = some ("pyUnloop2At", d)
      ∧ d.params = ["k", "DW", "clW", "md", "x0"]
      ∧ d.body = SExpr.iteCmp CmpOp.eq (SExpr.var "k") (SExpr.lit 0) (SExpr.var "x0")
          (SExpr.app "unloop2Step"
            [SExpr.var "clW", SExpr.var "md",
             SExpr.app "pyUnloop2At"
               [(SExpr.var "k").sub (SExpr.lit 1), SExpr.var "DW", SExpr.var "clW",
                SExpr.var "md", SExpr.var "x0"],
             (SExpr.var "clW").add ((SExpr.var "k").sub (SExpr.lit 1))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gPyUnloop2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "pyUnloop2") = some ("pyUnloop2", d)
      ∧ d.params = ["DW", "clW", "md", "x0"]
      ∧ d.body = SExpr.app "pyUnloop2At"
          [(SExpr.var "DW").sub (SExpr.var "clW"), SExpr.var "DW", SExpr.var "clW",
           SExpr.var "md", SExpr.var "x0"] :=
  ⟨_, rfl, rfl, rfl⟩

/-! ## §2 The recursion, evaluated -/

/-- **`pyUnloop2At(k, D, cl, md, x0)` is the `k`-prefix of the `unloop2StepNat` fold.**

No side condition.  `gUnloop2Step_value` needs `cl ≤ n`, and here `n = cl + (k-1)`, so it holds
outright at every level.  The forward proof's `clv + kv ≤ Dv` has no counterpart. -/
theorem gPyUnloop2At_value :
    ∀ (kv F : Nat) (c : Ctx) (K DW CL MD X0 : SExpr) (Dv clv mdv x0v : Nat),
      SExpr.evalF gDefs (2 * kv + F + 4) c K = ((kv : Nat) : ℂ) →
      SExpr.evalF gDefs (2 * kv + F + 4) c DW = ((Dv : Nat) : ℂ) →
      SExpr.evalF gDefs (2 * kv + F + 4) c CL = ((clv : Nat) : ℂ) →
      SExpr.evalF gDefs (2 * kv + F + 4) c MD = ((mdv : Nat) : ℂ) →
      SExpr.evalF gDefs (2 * kv + F + 4) c X0 = ((x0v : Nat) : ℂ) →
      SExpr.evalF gDefs (2 * kv + F + 5) c (SExpr.app "pyUnloop2At" [K, DW, CL, MD, X0])
        = (((List.range kv).foldl
              (fun y t => unloop2StepNat clv mdv y (clv + t)) x0v : Nat) : ℂ) := by
  intro kv
  induction kv with
  | zero =>
      intro F c K DW CL MD X0 Dv clv mdv x0v hK hDW hCL hMD hX0
      obtain ⟨d, hfind, hparams, hbody⟩ := gPyUnloop2At_lookup
      show SExpr.evalF gDefs ((2 * 0 + F + 4) + 1) c _ = _
      rw [evalF_app_any gDefs (2 * 0 + F + 4) c "pyUnloop2At" "pyUnloop2At"
            [K, DW, CL, MD, X0] d hfind, hparams, hbody]
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
        hK, hDW, hCL, hMD, hX0, List.range_zero, List.foldl_nil]
      exact valN_iteCmp_eq gDefs (2 * 0 + F + 4) _ _ _ _ _ 0 0 x0v
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _)
        (fun _ => valN_var _ _ _ _ _ rfl)
        (fun h => absurd rfl h)
  | succ k ih =>
      intro F c K DW CL MD X0 Dv clv mdv x0v hK hDW hCL hMD hX0
      have e6 : 2 * (k + 1) + F + 4 = 2 * k + F + 6 := by omega
      have e7 : 2 * (k + 1) + F + 5 = 2 * k + F + 7 := by omega
      rw [e6] at hK hDW hCL hMD hX0
      rw [e7]
      obtain ⟨d, hfind, hparams, hbody⟩ := gPyUnloop2At_lookup
      show SExpr.evalF gDefs ((2 * k + F + 6) + 1) c _ = _
      rw [evalF_app_any gDefs (2 * k + F + 6) c "pyUnloop2At" "pyUnloop2At"
            [K, DW, CL, MD, X0] d hfind, hparams, hbody]
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
        hK, hDW, hCL, hMD, hX0]
      set c2 : Ctx := { c with vars := [("k", ((k + 1 : Nat) : ℂ)), ("DW", ((Dv : Nat) : ℂ)),
          ("clW", ((clv : Nat) : ℂ)), ("md", ((mdv : Nat) : ℂ)),
          ("x0", ((x0v : Nat) : ℂ))] ++ c.vars } with hc2
      have vk : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "k") = ((k + 1 : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have vDW : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "DW") = ((Dv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have vcl : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "clW") = ((clv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have vmd : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "md") = ((mdv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have vx0 : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "x0") = ((x0v : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have vkm : ∀ f, SExpr.evalF gDefs f c2 ((SExpr.var "k").sub (SExpr.lit 1))
          = ((k : Nat) : ℂ) := by
        intro f
        have := valN_sub gDefs f c2 (SExpr.var "k") (SExpr.lit 1) (k + 1) 1
          (vk f) (evalF_lit_any _ _ _ _) (by omega)
        simpa using this
      have vN : ∀ f, SExpr.evalF gDefs f c2
          ((SExpr.var "clW").add ((SExpr.var "k").sub (SExpr.lit 1)))
          = ((clv + k : Nat) : ℂ) :=
        fun f => evalF_add_nat gDefs f c2 _ _ clv k (vcl f) (vkm f)
      have hrec : SExpr.evalF gDefs (2 * k + F + 5) c2
          (SExpr.app "pyUnloop2At"
            [(SExpr.var "k").sub (SExpr.lit 1), SExpr.var "DW", SExpr.var "clW",
             SExpr.var "md", SExpr.var "x0"])
          = (((List.range k).foldl
                (fun y t => unloop2StepNat clv mdv y (clv + t)) x0v : Nat) : ℂ) :=
        ih F c2 _ _ _ _ _ Dv clv mdv x0v (vkm _) (vDW _) (vcl _) (vmd _) (vx0 _)
      refine valN_iteCmp_eq gDefs (2 * k + F + 6) c2 _ _ _ _ (k + 1) 0 _
        (vk _) (evalF_lit_any _ _ _ _) (fun h => absurd h (by omega)) (fun _ => ?_)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact gUnloop2Step_value (2 * k + F + 2) c2 _ _ _ _ clv mdv
        ((List.range k).foldl (fun y t => unloop2StepNat clv mdv y (clv + t)) x0v)
        (clv + k) (vcl _) (vmd _) hrec (vN _) (by omega)

/-! ## §3 `pyUnloop2` — what `gUnloop2`'s `assumes`/`ensures` pair rests on -/

/-- **`pyUnloop2(D, cl, md, x0)` is the full `D-cl`-trip fold**, at index `cl+t` on trip
`t` — exactly the order and index `Unloop2Row`'s state column runs. -/
theorem gPyUnloop2_value (F : Nat) (c : Ctx) (DW CL MD X0 : SExpr) (Dv clv mdv x0v : Nat)
    (hDW : SExpr.evalF gDefs (2 * (Dv - clv) + F + 5) c DW = ((Dv : Nat) : ℂ))
    (hCL : SExpr.evalF gDefs (2 * (Dv - clv) + F + 5) c CL = ((clv : Nat) : ℂ))
    (hMD : SExpr.evalF gDefs (2 * (Dv - clv) + F + 5) c MD = ((mdv : Nat) : ℂ))
    (hX0 : SExpr.evalF gDefs (2 * (Dv - clv) + F + 5) c X0 = ((x0v : Nat) : ℂ))
    (hcl : clv ≤ Dv) :
    SExpr.evalF gDefs (2 * (Dv - clv) + F + 6) c (SExpr.app "pyUnloop2" [DW, CL, MD, X0])
      = (((List.range (Dv - clv)).foldl
            (fun y t => unloop2StepNat clv mdv y (clv + t)) x0v : Nat) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPyUnloop2_lookup
  show SExpr.evalF gDefs ((2 * (Dv - clv) + F + 5) + 1) c _ = _
  rw [evalF_app_any gDefs (2 * (Dv - clv) + F + 5) c "pyUnloop2" "pyUnloop2"
        [DW, CL, MD, X0] d hfind, hparams, hbody]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    hDW, hCL, hMD, hX0]
  set c2 : Ctx := { c with vars := [("DW", ((Dv : Nat) : ℂ)), ("clW", ((clv : Nat) : ℂ)),
      ("md", ((mdv : Nat) : ℂ)), ("x0", ((x0v : Nat) : ℂ))] ++ c.vars } with hc2
  have vDW : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "DW") = ((Dv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vcl : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "clW") = ((clv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vmd : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "md") = ((mdv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vx0 : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "x0") = ((x0v : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vKK : ∀ f, SExpr.evalF gDefs f c2 ((SExpr.var "DW").sub (SExpr.var "clW"))
      = ((Dv - clv : Nat) : ℂ) :=
    fun f => valN_sub gDefs f c2 _ _ Dv clv (vDW f) (vcl f) hcl
  exact gPyUnloop2At_value (Dv - clv) F c2 _ _ _ _ _ Dv clv mdv x0v
    (vKK _) (vDW _) (vcl _) (vmd _) (vx0 _)

end FormalRV.Audit.Gidney2025.Unloop2LoopValue
