import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2Arith
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Adders

/-!
# `loop2Step` evaluates to `Loop2Arith.loop2StepNat`

This module bridges `gLoop2Step`'s `ensures`, which names `loop2Step(cl, modulus, x, n)` as an `SExpr` in
the artifact's own `DefEnv`, to the `Nat` that `Loop2Arith` computes. It is the standard `evalF_app_any`
and `valN_*` descent, four defines deep and so four fuels (`loop2Step` → `l2fix` → `bit`, `l2thr`; and
`l2sub` → `l2thr`): `gL2Thr_value`, `gL2Sub_value`, `gL2Fix_value` and `gLoop2Step_value`, and for the
inverse chain `gU2Borrow_value`, `gU2Add_value` and `gUnloop2Step_value`.

## Subtraction side conditions

Every `SExpr.sub` costs a side condition: `evalF` subtracts in ℂ and `Loop2Arith` subtracts in ℕ, so
`valN_sub` demands `y ≤ x` at each of the four occurrences. Three are free (`m % k ≤ m`, and
`thr % 2^(n+1) < 2^(n+1)`); the fourth, `clW ≤ n` inside `l2thr`, is a genuine hypothesis, the block's
own `requires` conjunct `cl ≤ n`, so that conjunct is load-bearing too
(`l2thr_exponent_diverges_without_cl_le_n`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop2Arith

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs gBit_app_value)

/-! ## §1 `l2thr(clW, md, n) = md * 2^(n − clW)` -/

theorem gL2Thr_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "l2thr") = some ("l2thr", d)
      ∧ d.params = ["clW", "md", "n"]
      ∧ d.body = SExpr.mul (SExpr.var "md")
          (SExpr.pow (SExpr.lit 2) (SExpr.sub (SExpr.var "n") (SExpr.var "clW"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gL2Thr_value (F : Nat) (c : Ctx) (CL MD N : SExpr) (clv mdv nv : Nat)
    (hCL : SExpr.evalF gDefs F c CL = ((clv : Nat) : ℂ))
    (hMD : SExpr.evalF gDefs F c MD = ((mdv : Nat) : ℂ))
    (hN : SExpr.evalF gDefs F c N = ((nv : Nat) : ℂ))
    (hle : clv ≤ nv) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "l2thr" [CL, MD, N])
      = ((l2thrNat clv mdv nv : Nat) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gL2Thr_lookup
  rw [evalF_app_any gDefs F c "l2thr" "l2thr" [CL, MD, N] d hfind, hparams, hbody]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, hCL, hMD, hN]
  set c2 : Ctx := { c with vars := [("clW", ((clv : Nat) : ℂ)), ("md", ((mdv : Nat) : ℂ)),
      ("n", ((nv : Nat) : ℂ))] ++ c.vars } with hc2
  have vcl : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "clW") = ((clv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vmd : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "md") = ((mdv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vn : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "n") = ((nv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  exact evalF_mul_nat _ _ _ _ _ mdv (2 ^ (nv - clv)) (vmd _)
    (valN_pow _ _ _ _ _ 2 (nv - clv) (evalF_lit_any _ _ _ _)
      (valN_sub _ _ _ _ _ nv clv (vn _) (vcl _) hle))

/-! ## §2 `l2sub` -/

theorem gL2Sub_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "l2sub") = some ("l2sub", d)
      ∧ d.params = ["clW", "md", "x", "n"]
      ∧ d.body = SExpr.add
          (SExpr.sub (SExpr.var "x")
            (SExpr.mod (SExpr.var "x")
              (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1)))))
          (SExpr.mod
            (SExpr.sub
              (SExpr.add
                (SExpr.mod (SExpr.var "x")
                  (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1))))
                (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1))))
              (SExpr.mod (SExpr.app "l2thr" [SExpr.var "clW", SExpr.var "md", SExpr.var "n"])
                (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1)))))
            (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1)))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gL2Sub_value (F : Nat) (c : Ctx) (CL MD X N : SExpr) (clv mdv xv nv : Nat)
    (hCL : SExpr.evalF gDefs (F + 1) c CL = ((clv : Nat) : ℂ))
    (hMD : SExpr.evalF gDefs (F + 1) c MD = ((mdv : Nat) : ℂ))
    (hX : SExpr.evalF gDefs (F + 1) c X = ((xv : Nat) : ℂ))
    (hN : SExpr.evalF gDefs (F + 1) c N = ((nv : Nat) : ℂ))
    (hle : clv ≤ nv) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "l2sub" [CL, MD, X, N])
      = ((l2subNat clv mdv xv nv : Nat) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gL2Sub_lookup
  rw [evalF_app_any gDefs (F + 1) c "l2sub" "l2sub" [CL, MD, X, N] d hfind, hparams, hbody]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    hCL, hMD, hX, hN]
  set c2 : Ctx := { c with vars := [("clW", ((clv : Nat) : ℂ)), ("md", ((mdv : Nat) : ℂ)),
      ("x", ((xv : Nat) : ℂ)), ("n", ((nv : Nat) : ℂ))] ++ c.vars } with hc2
  have vcl : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "clW") = ((clv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vmd : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "md") = ((mdv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vx : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "x") = ((xv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vn : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "n") = ((nv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hpos : 0 < 2 ^ (nv + 1) := by positivity
  have hpow : ∀ f, SExpr.evalF gDefs f c2
      (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1)))
      = ((2 ^ (nv + 1) : Nat) : ℂ) :=
    fun f => valN_pow _ _ _ _ _ 2 (nv + 1) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ nv 1 (vn _) (evalF_lit_any _ _ _ _))
  have hmodx : ∀ f, SExpr.evalF gDefs f c2
      (SExpr.mod (SExpr.var "x")
        (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1))))
      = ((xv % 2 ^ (nv + 1) : Nat) : ℂ) :=
    fun f => valN_mod _ _ _ _ _ xv (2 ^ (nv + 1)) (vx _) (hpow _) hpos
  have hthr : SExpr.evalF gDefs (F + 1) c2
      (SExpr.app "l2thr" [SExpr.var "clW", SExpr.var "md", SExpr.var "n"])
      = ((l2thrNat clv mdv nv : Nat) : ℂ) :=
    gL2Thr_value F c2 _ _ _ clv mdv nv (vcl _) (vmd _) (vn _) hle
  have hmodthr : SExpr.evalF gDefs (F + 1) c2
      (SExpr.mod (SExpr.app "l2thr" [SExpr.var "clW", SExpr.var "md", SExpr.var "n"])
        (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1))))
      = ((l2thrNat clv mdv nv % 2 ^ (nv + 1) : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ _ (2 ^ (nv + 1)) hthr (hpow _) hpos
  refine evalF_add_nat _ _ _ _ _ _ _ ?_ ?_
  · exact valN_sub _ _ _ _ _ xv (xv % 2 ^ (nv + 1)) (vx _) (hmodx _) (Nat.mod_le _ _)
  · refine valN_mod _ _ _ _ _ _ (2 ^ (nv + 1)) ?_ (hpow _) hpos
    refine valN_sub _ _ _ _ _ (xv % 2 ^ (nv + 1) + 2 ^ (nv + 1))
      (l2thrNat clv mdv nv % 2 ^ (nv + 1))
      (evalF_add_nat _ _ _ _ _ _ _ (hmodx _) (hpow _)) hmodthr ?_
    have := Nat.mod_lt (l2thrNat clv mdv nv) hpos
    omega

/-! ## §3 `l2fix` — the one `iteCmp` in the chain -/

theorem gL2Fix_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "l2fix") = some ("l2fix", d)
      ∧ d.params = ["clW", "md", "y", "n"]
      ∧ d.body = SExpr.iteCmp CmpOp.eq
          (SExpr.app "bit" [SExpr.var "y", SExpr.var "n"]) (SExpr.lit 1)
          (SExpr.add
            (SExpr.sub (SExpr.var "y")
              (SExpr.mod (SExpr.var "y") (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))))
            (SExpr.mod
              (SExpr.add
                (SExpr.mod (SExpr.var "y") (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))
                (SExpr.app "l2thr" [SExpr.var "clW", SExpr.var "md", SExpr.var "n"]))
              (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))))
          (SExpr.var "y") :=
  ⟨_, rfl, rfl, rfl⟩

theorem gL2Fix_value (F : Nat) (c : Ctx) (CL MD Y N : SExpr) (clv mdv yv nv : Nat)
    (hCL : SExpr.evalF gDefs (F + 1) c CL = ((clv : Nat) : ℂ))
    (hMD : SExpr.evalF gDefs (F + 1) c MD = ((mdv : Nat) : ℂ))
    (hY : SExpr.evalF gDefs (F + 1) c Y = ((yv : Nat) : ℂ))
    (hN : SExpr.evalF gDefs (F + 1) c N = ((nv : Nat) : ℂ))
    (hle : clv ≤ nv) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "l2fix" [CL, MD, Y, N])
      = ((l2fixNat clv mdv yv nv : Nat) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gL2Fix_lookup
  rw [evalF_app_any gDefs (F + 1) c "l2fix" "l2fix" [CL, MD, Y, N] d hfind, hparams, hbody]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    hCL, hMD, hY, hN]
  set c2 : Ctx := { c with vars := [("clW", ((clv : Nat) : ℂ)), ("md", ((mdv : Nat) : ℂ)),
      ("y", ((yv : Nat) : ℂ)), ("n", ((nv : Nat) : ℂ))] ++ c.vars } with hc2
  have vcl : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "clW") = ((clv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vmd : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "md") = ((mdv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vy : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "y") = ((yv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vn : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "n") = ((nv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hpos : 0 < 2 ^ nv := by positivity
  have hpow : ∀ f, SExpr.evalF gDefs f c2 (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))
      = ((2 ^ nv : Nat) : ℂ) :=
    fun f => valN_pow _ _ _ _ _ 2 nv (evalF_lit_any _ _ _ _) (vn _)
  have hbit : SExpr.evalF gDefs (F + 1) c2 (SExpr.app "bit" [SExpr.var "y", SExpr.var "n"])
      = ((if yv.testBit nv then 1 else 0 : Nat) : ℂ) :=
    gBit_app_value F c2 _ _ yv nv (vy _) (vn _)
  have hmody : SExpr.evalF gDefs (F + 1) c2
      (SExpr.mod (SExpr.var "y") (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))
      = ((yv % 2 ^ nv : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ yv (2 ^ nv) (vy _) (hpow _) hpos
  have hthr : SExpr.evalF gDefs (F + 1) c2
      (SExpr.app "l2thr" [SExpr.var "clW", SExpr.var "md", SExpr.var "n"])
      = ((l2thrNat clv mdv nv : Nat) : ℂ) :=
    gL2Thr_value F c2 _ _ _ clv mdv nv (vcl _) (vmd _) (vn _) hle
  refine valN_iteCmp_eq gDefs (F + 1) c2 _ _ _ _
    (if yv.testBit nv then 1 else 0) 1 (l2fixNat clv mdv yv nv) hbit (evalF_lit_any _ _ _ _)
    (fun hx => ?_) (fun hx => ?_)
  · have hb : yv.testBit nv = true := by
      by_cases h : yv.testBit nv
      · exact h
      · simp [h] at hx
    rw [l2fixNat, ite_eq_left hb]
    exact evalF_add_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ yv (yv % 2 ^ nv) (vy _) hmody (Nat.mod_le _ _))
      (valN_mod _ _ _ _ _ _ (2 ^ nv)
        (evalF_add_nat _ _ _ _ _ _ _ hmody hthr) (hpow _) hpos)
  · have hb : yv.testBit nv = false := by
      by_cases h : yv.testBit nv
      · simp [h] at hx
      · simpa using! h
    rw [l2fixNat, ite_eq_right (by simp [hb])]
    exact vy _

/-! ## §4 `loop2Step` -/

theorem gLoop2Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "loop2Step") = some ("loop2Step", d)
      ∧ d.params = ["clW", "md", "x", "n"]
      ∧ d.body = SExpr.app "l2fix"
          [SExpr.var "clW", SExpr.var "md",
           SExpr.app "l2sub" [SExpr.var "clW", SExpr.var "md", SExpr.var "x", SExpr.var "n"],
           SExpr.var "n"] :=
  ⟨_, rfl, rfl, rfl⟩

/-- **The `.prog`'s `loop2Step` is `Loop2Arith.loop2StepNat`.**
`cl ≤ n` is the block's own `requires` conjunct and it is spent here, on the `SExpr.sub` inside
`l2thr` — a second, independent reason that conjunct is load-bearing. -/
theorem gLoop2Step_value (F : Nat) (c : Ctx) (CL MD X N : SExpr) (clv mdv xv nv : Nat)
    (hCL : SExpr.evalF gDefs (F + 3) c CL = ((clv : Nat) : ℂ))
    (hMD : SExpr.evalF gDefs (F + 3) c MD = ((mdv : Nat) : ℂ))
    (hX : SExpr.evalF gDefs (F + 3) c X = ((xv : Nat) : ℂ))
    (hN : SExpr.evalF gDefs (F + 3) c N = ((nv : Nat) : ℂ))
    (hle : clv ≤ nv) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "loop2Step" [CL, MD, X, N])
      = ((loop2StepNat clv mdv xv nv : Nat) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop2Step_lookup
  rw [evalF_app_any gDefs (F + 3) c "loop2Step" "loop2Step" [CL, MD, X, N] d hfind,
    hparams, hbody]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    hCL, hMD, hX, hN]
  set c2 : Ctx := { c with vars := [("clW", ((clv : Nat) : ℂ)), ("md", ((mdv : Nat) : ℂ)),
      ("x", ((xv : Nat) : ℂ)), ("n", ((nv : Nat) : ℂ))] ++ c.vars } with hc2
  have vcl : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "clW") = ((clv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vmd : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "md") = ((mdv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vx : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "x") = ((xv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vn : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "n") = ((nv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hsub : SExpr.evalF gDefs (F + 2) c2
      (SExpr.app "l2sub" [SExpr.var "clW", SExpr.var "md", SExpr.var "x", SExpr.var "n"])
      = ((l2subNat clv mdv xv nv : Nat) : ℂ) :=
    gL2Sub_value F c2 _ _ _ _ clv mdv xv nv (vcl _) (vmd _) (vx _) (vn _) hle
  exact gL2Fix_value (F + 1) c2 _ _ _ _ clv mdv (l2subNat clv mdv xv nv) nv
    (vcl _) (vmd _) hsub (vn _) hle

/-! ## §5 The inverse chain — `unloop2Step`

The same descent, and `gL2Thr_value` is reused verbatim: both `u2borrow` and `u2add` call the
same `l2thr`.  `u2borrow`'s `iteCmp` guard is on the INPUT's bit `n`, exactly as `l2fix`'s is on
its own input's — so `valN_iteCmp_eq` + `gBit_app_value` carry over unchanged. -/

theorem gU2Borrow_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "u2borrow") = some ("u2borrow", d)
      ∧ d.params = ["clW", "md", "x", "n"]
      ∧ d.body = SExpr.iteCmp CmpOp.eq
          (SExpr.app "bit" [SExpr.var "x", SExpr.var "n"]) (SExpr.lit 1)
          (SExpr.add
            (SExpr.sub (SExpr.var "x")
              (SExpr.mod (SExpr.var "x") (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))))
            (SExpr.mod
              (SExpr.sub
                (SExpr.add
                  (SExpr.mod (SExpr.var "x") (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))
                  (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))
                (SExpr.mod (SExpr.app "l2thr" [SExpr.var "clW", SExpr.var "md", SExpr.var "n"])
                  (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))))
              (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))))
          (SExpr.var "x") :=
  ⟨_, rfl, rfl, rfl⟩

theorem gU2Borrow_value (F : Nat) (c : Ctx) (CL MD X N : SExpr) (clv mdv xv nv : Nat)
    (hCL : SExpr.evalF gDefs (F + 1) c CL = ((clv : Nat) : ℂ))
    (hMD : SExpr.evalF gDefs (F + 1) c MD = ((mdv : Nat) : ℂ))
    (hX : SExpr.evalF gDefs (F + 1) c X = ((xv : Nat) : ℂ))
    (hN : SExpr.evalF gDefs (F + 1) c N = ((nv : Nat) : ℂ))
    (hle : clv ≤ nv) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "u2borrow" [CL, MD, X, N])
      = ((u2borrowNat clv mdv xv nv : Nat) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gU2Borrow_lookup
  rw [evalF_app_any gDefs (F + 1) c "u2borrow" "u2borrow" [CL, MD, X, N] d hfind, hparams, hbody]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    hCL, hMD, hX, hN]
  set c2 : Ctx := { c with vars := [("clW", ((clv : Nat) : ℂ)), ("md", ((mdv : Nat) : ℂ)),
      ("x", ((xv : Nat) : ℂ)), ("n", ((nv : Nat) : ℂ))] ++ c.vars } with hc2
  have vcl : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "clW") = ((clv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vmd : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "md") = ((mdv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vx : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "x") = ((xv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vn : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "n") = ((nv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hpos : 0 < 2 ^ nv := by positivity
  have hpow : ∀ f, SExpr.evalF gDefs f c2 (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))
      = ((2 ^ nv : Nat) : ℂ) :=
    fun f => valN_pow _ _ _ _ _ 2 nv (evalF_lit_any _ _ _ _) (vn _)
  have hmodx : ∀ f, SExpr.evalF gDefs f c2
      (SExpr.mod (SExpr.var "x") (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))
      = ((xv % 2 ^ nv : Nat) : ℂ) :=
    fun f => valN_mod _ _ _ _ _ xv (2 ^ nv) (vx _) (hpow _) hpos
  have hbit : SExpr.evalF gDefs (F + 1) c2 (SExpr.app "bit" [SExpr.var "x", SExpr.var "n"])
      = ((if xv.testBit nv then 1 else 0 : Nat) : ℂ) :=
    gBit_app_value F c2 _ _ xv nv (vx _) (vn _)
  have hthr : SExpr.evalF gDefs (F + 1) c2
      (SExpr.app "l2thr" [SExpr.var "clW", SExpr.var "md", SExpr.var "n"])
      = ((l2thrNat clv mdv nv : Nat) : ℂ) :=
    gL2Thr_value F c2 _ _ _ clv mdv nv (vcl _) (vmd _) (vn _) hle
  have hmodthr : SExpr.evalF gDefs (F + 1) c2
      (SExpr.mod (SExpr.app "l2thr" [SExpr.var "clW", SExpr.var "md", SExpr.var "n"])
        (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))
      = ((l2thrNat clv mdv nv % 2 ^ nv : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ _ (2 ^ nv) hthr (hpow _) hpos
  refine valN_iteCmp_eq gDefs (F + 1) c2 _ _ _ _
    (if xv.testBit nv then 1 else 0) 1 (u2borrowNat clv mdv xv nv) hbit (evalF_lit_any _ _ _ _)
    (fun hx2 => ?_) (fun hx2 => ?_)
  · have hb : xv.testBit nv = true := by
      by_cases h : xv.testBit nv
      · exact h
      · simp [h] at hx2
    rw [u2borrowNat, ite_eq_left hb]
    refine evalF_add_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ xv (xv % 2 ^ nv) (vx _) (hmodx _) (Nat.mod_le _ _)) ?_
    refine valN_mod _ _ _ _ _ _ (2 ^ nv) ?_ (hpow _) hpos
    refine valN_sub _ _ _ _ _ (xv % 2 ^ nv + 2 ^ nv) (l2thrNat clv mdv nv % 2 ^ nv)
      (evalF_add_nat _ _ _ _ _ _ _ (hmodx _) (hpow _)) hmodthr ?_
    have := Nat.mod_lt (l2thrNat clv mdv nv) hpos
    omega
  · have hb : xv.testBit nv = false := by
      by_cases h : xv.testBit nv
      · simp [h] at hx2
      · simpa using! h
    rw [u2borrowNat, ite_eq_right (by simp [hb])]
    exact vx _

theorem gU2Add_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "u2add") = some ("u2add", d)
      ∧ d.params = ["clW", "md", "y", "n"]
      ∧ d.body = SExpr.add
          (SExpr.sub (SExpr.var "y")
            (SExpr.mod (SExpr.var "y")
              (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1)))))
          (SExpr.mod
            (SExpr.add
              (SExpr.mod (SExpr.var "y")
                (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1))))
              (SExpr.app "l2thr" [SExpr.var "clW", SExpr.var "md", SExpr.var "n"]))
            (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1)))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gU2Add_value (F : Nat) (c : Ctx) (CL MD Y N : SExpr) (clv mdv yv nv : Nat)
    (hCL : SExpr.evalF gDefs (F + 1) c CL = ((clv : Nat) : ℂ))
    (hMD : SExpr.evalF gDefs (F + 1) c MD = ((mdv : Nat) : ℂ))
    (hY : SExpr.evalF gDefs (F + 1) c Y = ((yv : Nat) : ℂ))
    (hN : SExpr.evalF gDefs (F + 1) c N = ((nv : Nat) : ℂ))
    (hle : clv ≤ nv) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "u2add" [CL, MD, Y, N])
      = ((u2addNat clv mdv yv nv : Nat) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gU2Add_lookup
  rw [evalF_app_any gDefs (F + 1) c "u2add" "u2add" [CL, MD, Y, N] d hfind, hparams, hbody]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    hCL, hMD, hY, hN]
  set c2 : Ctx := { c with vars := [("clW", ((clv : Nat) : ℂ)), ("md", ((mdv : Nat) : ℂ)),
      ("y", ((yv : Nat) : ℂ)), ("n", ((nv : Nat) : ℂ))] ++ c.vars } with hc2
  have vcl : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "clW") = ((clv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vmd : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "md") = ((mdv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vy : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "y") = ((yv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vn : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "n") = ((nv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hpos : 0 < 2 ^ (nv + 1) := by positivity
  have hpow : ∀ f, SExpr.evalF gDefs f c2
      (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1)))
      = ((2 ^ (nv + 1) : Nat) : ℂ) :=
    fun f => valN_pow _ _ _ _ _ 2 (nv + 1) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ nv 1 (vn _) (evalF_lit_any _ _ _ _))
  have hmody : ∀ f, SExpr.evalF gDefs f c2
      (SExpr.mod (SExpr.var "y")
        (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "n") (SExpr.lit 1))))
      = ((yv % 2 ^ (nv + 1) : Nat) : ℂ) :=
    fun f => valN_mod _ _ _ _ _ yv (2 ^ (nv + 1)) (vy _) (hpow _) hpos
  have hthr : SExpr.evalF gDefs (F + 1) c2
      (SExpr.app "l2thr" [SExpr.var "clW", SExpr.var "md", SExpr.var "n"])
      = ((l2thrNat clv mdv nv : Nat) : ℂ) :=
    gL2Thr_value F c2 _ _ _ clv mdv nv (vcl _) (vmd _) (vn _) hle
  exact evalF_add_nat _ _ _ _ _ _ _
    (valN_sub _ _ _ _ _ yv (yv % 2 ^ (nv + 1)) (vy _) (hmody _) (Nat.mod_le _ _))
    (valN_mod _ _ _ _ _ _ (2 ^ (nv + 1))
      (evalF_add_nat _ _ _ _ _ _ _ (hmody _) hthr) (hpow _) hpos)

theorem gUnloop2Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "unloop2Step") = some ("unloop2Step", d)
      ∧ d.params = ["clW", "md", "x", "n"]
      ∧ d.body = SExpr.app "u2add"
          [SExpr.var "clW", SExpr.var "md",
           SExpr.app "u2borrow" [SExpr.var "clW", SExpr.var "md", SExpr.var "x", SExpr.var "n"],
           SExpr.var "n"] :=
  ⟨_, rfl, rfl, rfl⟩

/-- **The `.prog`'s `unloop2Step` is `Loop2Arith.unloop2StepNat`.** -/
theorem gUnloop2Step_value (F : Nat) (c : Ctx) (CL MD X N : SExpr) (clv mdv xv nv : Nat)
    (hCL : SExpr.evalF gDefs (F + 3) c CL = ((clv : Nat) : ℂ))
    (hMD : SExpr.evalF gDefs (F + 3) c MD = ((mdv : Nat) : ℂ))
    (hX : SExpr.evalF gDefs (F + 3) c X = ((xv : Nat) : ℂ))
    (hN : SExpr.evalF gDefs (F + 3) c N = ((nv : Nat) : ℂ))
    (hle : clv ≤ nv) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "unloop2Step" [CL, MD, X, N])
      = ((unloop2StepNat clv mdv xv nv : Nat) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gUnloop2Step_lookup
  rw [evalF_app_any gDefs (F + 3) c "unloop2Step" "unloop2Step" [CL, MD, X, N] d hfind,
    hparams, hbody]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    hCL, hMD, hX, hN]
  set c2 : Ctx := { c with vars := [("clW", ((clv : Nat) : ℂ)), ("md", ((mdv : Nat) : ℂ)),
      ("x", ((xv : Nat) : ℂ)), ("n", ((nv : Nat) : ℂ))] ++ c.vars } with hc2
  have vcl : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "clW") = ((clv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vmd : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "md") = ((mdv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vx : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "x") = ((xv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vn : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "n") = ((nv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hbor : SExpr.evalF gDefs (F + 2) c2
      (SExpr.app "u2borrow" [SExpr.var "clW", SExpr.var "md", SExpr.var "x", SExpr.var "n"])
      = ((u2borrowNat clv mdv xv nv : Nat) : ℂ) :=
    gU2Borrow_value F c2 _ _ _ _ clv mdv xv nv (vcl _) (vmd _) (vx _) (vn _) hle
  exact gU2Add_value (F + 1) c2 _ _ _ _ clv mdv (u2borrowNat clv mdv xv nv) nv
    (vcl _) (vmd _) hbor (vn _) hle

/-! ## §V Anti-vacuity -/

section AntiVacuity

/-- Control.  `cl ≤ n` is really spent, and on the `SExpr.sub` inside `l2thr`: ℕ subtraction is
monus and ℂ subtraction is not.  At `clW = 1, n = 0` the artifact's exponent is `-1` and
`l2thrNat`'s is `0`, so the two readings differ by a factor of two.  `valN_sub`'s `hle` is the
only thing keeping them together, and it is the block's own `requires` conjunct. -/
theorem l2thr_exponent_diverges_without_cl_le_n :
    ((0 : ℤ) - 1) ≠ (((0 - 1 : Nat)) : ℤ)
      ∧ (2 : ℚ) ^ ((0 : ℤ) - 1) ≠ ((2 ^ (0 - 1 : Nat) : Nat) : ℚ) := by
  refine ⟨by decide, ?_⟩
  norm_num

end AntiVacuity

end FormalRV.Audit.Gidney2025.Loop2Arith
