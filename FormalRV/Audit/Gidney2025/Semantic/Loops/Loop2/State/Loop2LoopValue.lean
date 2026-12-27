import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.State.Loop2Value

/-!
# Recursive `pyLoop2At` evaluates to the `loop2StepNat` fold

This module evaluates the loop: `pyLoop2At`, which the parser compiles into a single body guarded by
`iteCmp .eq k 0`, and `pyLoop2` on top of it (`gPyLoop2At_value`, `gPyLoop2_value`). This is the value
column `gLoop2`'s `ensures` cites, and the partner of `Loop2Row`'s state column; `Loop2Value` evaluates
the four non-recursive defines behind one long-division step. `pyLoop2_trip_is_loop2StepNat` shows that
the reference model's trip is `loop2StepNat`; it is stated on the raw arithmetic of the model's fold
body, and this module does not cite the model itself.

## Fuel

A recursive `define` is fuel-bounded, and the bound is in the statement. `SExpr.evalF`'s `.app` arm is
the only fuel-consuming one, so past the fuel the recursion bottoms out at `0` and the clause silently
reads `= 0` (`pyLoop2At_at_zero_fuel_reads_zero`). Here the cost is exactly two per level (the
`.app "pyLoop2At"` and the `.app "loop2Step"` carrying it) on top of `loop2Step`'s own four, which is
why every statement is at `2*k + F + 5` and never at a numeral; `iteCmp` consumes none.

## Numerical check

The reference model, the `loop2StepNat` fold and the `iteCmp` recursion the parser produced agree over
`D ∈ [3,12]`, every `cl ∈ [2,D]`, every `modulus < 2^cl`, every `x0` in the block's domain (capped at
200), and every prefix length `k`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop2LoopValue

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.Loop2Arith
  (l2thrNat l2subNat l2fixNat loop2StepNat gLoop2Step_value)

/-! ## §1 The reference model's trip is `loop2StepNat`

The two spellings were written independently — one transcribing the paper's Python, one the
`.prog`'s `define` chain — and they agree on the nose.  The only gap is how the sign bit is read:
the model tests `(y / 2^n) % 2 == 1`, the define calls `bit(y, n)`. -/

theorem pyLoop2_trip_is_loop2StepNat (cl md x n : Nat) :
    (let thr := md * 2 ^ (n - cl)
     let lo := x % 2 ^ (n + 1)
     let hi := x - lo
     let x1 := hi + (lo + 2 ^ (n + 1) - thr % 2 ^ (n + 1)) % 2 ^ (n + 1)
     if (x1 / 2 ^ n) % 2 == 1 then
       let lo2 := x1 % 2 ^ n
       (x1 - lo2) + (lo2 + thr) % 2 ^ n
     else x1)
      = loop2StepNat cl md x n := by
  simp only [loop2StepNat, l2fixNat, l2subNat, l2thrNat, Nat.testBit_eq_decide_div_mod_eq,
    beq_iff_eq, decide_eq_true_eq]

/-! ## §2 The parse of `pyLoop2At`, pinned

READ OFF THE PARSE, NOT THE `.prog` TEXT.  The source writes TWO equations (`pyLoop2At(0, …)`
and `pyLoop2At(k+1, …)`); the parser folds them into ONE body guarded by `iteCmp .eq k 0`, with the
recursive argument spelled `k - 1` and the index `(DW - 1) - (k - 1)`.  A proof written against the
source's two-equation shape would be about a definition that does not exist. -/

theorem gPyLoop2At_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "pyLoop2At") = some ("pyLoop2At", d)
      ∧ d.params = ["k", "DW", "clW", "md", "x0"]
      ∧ d.body = SExpr.iteCmp CmpOp.eq (SExpr.var "k") (SExpr.lit 0) (SExpr.var "x0")
          (SExpr.app "loop2Step"
            [SExpr.var "clW", SExpr.var "md",
             SExpr.app "pyLoop2At"
               [(SExpr.var "k").sub (SExpr.lit 1), SExpr.var "DW", SExpr.var "clW",
                SExpr.var "md", SExpr.var "x0"],
             ((SExpr.var "DW").sub (SExpr.lit 1)).sub ((SExpr.var "k").sub (SExpr.lit 1))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gPyLoop2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "pyLoop2") = some ("pyLoop2", d)
      ∧ d.params = ["DW", "clW", "md", "x0"]
      ∧ d.body = SExpr.app "pyLoop2At"
          [(SExpr.var "DW").sub (SExpr.var "clW"), SExpr.var "DW", SExpr.var "clW",
           SExpr.var "md", SExpr.var "x0"] :=
  ⟨_, rfl, rfl, rfl⟩


/-! ## §3 The recursion, evaluated -/

/-- **`pyLoop2At(k, D, cl, md, x0)` IS THE `k`-PREFIX OF THE `loop2StepNat` FOLD.**

Induction on `k`, peeling the OUTERMOST application — the one the parser's `iteCmp` guard selects,
so the base case is the `then` branch and needs no arithmetic at all.

THE FUEL `2*k + F + 5` IS EXACT, AND EVERY PART OF IT IS LOAD-BEARING: `+1` for the
`.app "pyLoop2At"`, `+4` for the `loop2Step` chain under it (`gLoop2Step_value`'s own budget), and
`2` more per level because the recursive call sits INSIDE that `loop2Step`'s argument list.  State
it at a numeral and the clause silently reads `= 0` past the bound.

`clv + kv ≤ Dv` is what the ℂ arithmetic needs.  `SExpr.sub` is genuine subtraction, not `Nat`
monus, so `(DW-1)-(k-1)` is `Dv - kv` only while `kv ≤ Dv`; and `gLoop2Step_value`'s own `cl ≤ n`
becomes `clv ≤ Dv - 1 - j` at every level.  At the artifact's own trip count `kv = D - cl` the
hypothesis is TIGHT — it reads `cl ≤ cl`. -/
theorem gPyLoop2At_value :
    ∀ (kv F : Nat) (c : Ctx) (K DW CL MD X0 : SExpr) (Dv clv mdv x0v : Nat),
      SExpr.evalF gDefs (2 * kv + F + 4) c K = ((kv : Nat) : ℂ) →
      SExpr.evalF gDefs (2 * kv + F + 4) c DW = ((Dv : Nat) : ℂ) →
      SExpr.evalF gDefs (2 * kv + F + 4) c CL = ((clv : Nat) : ℂ) →
      SExpr.evalF gDefs (2 * kv + F + 4) c MD = ((mdv : Nat) : ℂ) →
      SExpr.evalF gDefs (2 * kv + F + 4) c X0 = ((x0v : Nat) : ℂ) →
      clv + kv ≤ Dv →
      SExpr.evalF gDefs (2 * kv + F + 5) c (SExpr.app "pyLoop2At" [K, DW, CL, MD, X0])
        = (((List.range kv).foldl
              (fun x t => loop2StepNat clv mdv x (Dv - 1 - t)) x0v : Nat) : ℂ) := by
  intro kv
  induction kv with
  | zero =>
      intro F c K DW CL MD X0 Dv clv mdv x0v hK hDW hCL hMD hX0 _
      obtain ⟨d, hfind, hparams, hbody⟩ := gPyLoop2At_lookup
      show SExpr.evalF gDefs ((2 * 0 + F + 4) + 1) c _ = _
      rw [evalF_app_any gDefs (2 * 0 + F + 4) c "pyLoop2At" "pyLoop2At"
            [K, DW, CL, MD, X0] d hfind, hparams, hbody]
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
        hK, hDW, hCL, hMD, hX0, List.range_zero, List.foldl_nil]
      exact valN_iteCmp_eq gDefs (2 * 0 + F + 4) _ _ _ _ _ 0 0 x0v
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _)
        (fun _ => valN_var _ _ _ _ _ rfl)
        (fun h => absurd rfl h)
  | succ k ih =>
      intro F c K DW CL MD X0 Dv clv mdv x0v hK hDW hCL hMD hX0 hle
      -- normalise every fuel to `2*k + F + <numeral>`: `2*(k+1)+F+n` is NOT defeq to it,
      -- because `F` sits between the two numerals.
      have e6 : 2 * (k + 1) + F + 4 = 2 * k + F + 6 := by omega
      have e7 : 2 * (k + 1) + F + 5 = 2 * k + F + 7 := by omega
      rw [e6] at hK hDW hCL hMD hX0
      rw [e7]
      obtain ⟨d, hfind, hparams, hbody⟩ := gPyLoop2At_lookup
      show SExpr.evalF gDefs ((2 * k + F + 6) + 1) c _ = _
      rw [evalF_app_any gDefs (2 * k + F + 6) c "pyLoop2At" "pyLoop2At"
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
      -- `k - 1` at level `k+1` is `k`
      have vkm : ∀ f, SExpr.evalF gDefs f c2 ((SExpr.var "k").sub (SExpr.lit 1))
          = ((k : Nat) : ℂ) := by
        intro f
        have := valN_sub gDefs f c2 (SExpr.var "k") (SExpr.lit 1) (k + 1) 1
          (vk f) (evalF_lit_any _ _ _ _) (by omega)
        simpa using! this
      -- the index this level runs at: `(DW-1) - (k-1) = Dv - 1 - k`
      have vN : ∀ f, SExpr.evalF gDefs f c2
          (((SExpr.var "DW").sub (SExpr.lit 1)).sub ((SExpr.var "k").sub (SExpr.lit 1)))
          = ((Dv - 1 - k : Nat) : ℂ) := by
        intro f
        exact valN_sub gDefs f c2 _ _ (Dv - 1) k
          (valN_sub gDefs f c2 _ _ Dv 1 (vDW f) (evalF_lit_any _ _ _ _) (by omega))
          (vkm f) (by omega)
      have hrec : SExpr.evalF gDefs (2 * k + F + 5) c2
          (SExpr.app "pyLoop2At"
            [(SExpr.var "k").sub (SExpr.lit 1), SExpr.var "DW", SExpr.var "clW",
             SExpr.var "md", SExpr.var "x0"])
          = (((List.range k).foldl
                (fun x t => loop2StepNat clv mdv x (Dv - 1 - t)) x0v : Nat) : ℂ) :=
        ih F c2 _ _ _ _ _ Dv clv mdv x0v (vkm _) (vDW _) (vcl _) (vmd _) (vx0 _) (by omega)
      refine valN_iteCmp_eq gDefs (2 * k + F + 6) c2 _ _ _ _ (k + 1) 0 _
        (vk _) (evalF_lit_any _ _ _ _) (fun h => absurd h (by omega)) (fun _ => ?_)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact gLoop2Step_value (2 * k + F + 2) c2 _ _ _ _ clv mdv
        ((List.range k).foldl (fun x t => loop2StepNat clv mdv x (Dv - 1 - t)) x0v)
        (Dv - 1 - k) (vcl _) (vmd _) hrec (vN _) (by omega)


/-! ## §4 `pyLoop2` — what `gLoop2`'s `ensures` actually cites -/

/-- **`pyLoop2(D, cl, md, x0)` IS THE FULL `D-cl`-TRIP FOLD.**

The trip count is the artifact's own `DW - clW`, and the fold is over `loop2StepNat` at index
`D-1-t` on trip `t` — which is EXACTLY the order and the index `FormalRV/Audit/Gidney2025/Semantic/Loops/Loop2/Composition/Loop2Row.lean`'s state
column runs (`l2F`'s trip `u` is at `m = D-3-u`, i.e. `n = m+2 = D-1-u`).  The value column and the
state column therefore meet without any re-indexing. -/
theorem gPyLoop2_value (F : Nat) (c : Ctx) (DW CL MD X0 : SExpr) (Dv clv mdv x0v : Nat)
    (hDW : SExpr.evalF gDefs (2 * (Dv - clv) + F + 5) c DW = ((Dv : Nat) : ℂ))
    (hCL : SExpr.evalF gDefs (2 * (Dv - clv) + F + 5) c CL = ((clv : Nat) : ℂ))
    (hMD : SExpr.evalF gDefs (2 * (Dv - clv) + F + 5) c MD = ((mdv : Nat) : ℂ))
    (hX0 : SExpr.evalF gDefs (2 * (Dv - clv) + F + 5) c X0 = ((x0v : Nat) : ℂ))
    (hcl : clv ≤ Dv) :
    SExpr.evalF gDefs (2 * (Dv - clv) + F + 6) c (SExpr.app "pyLoop2" [DW, CL, MD, X0])
      = (((List.range (Dv - clv)).foldl
            (fun x t => loop2StepNat clv mdv x (Dv - 1 - t)) x0v : Nat) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPyLoop2_lookup
  show SExpr.evalF gDefs ((2 * (Dv - clv) + F + 5) + 1) c _ = _
  rw [evalF_app_any gDefs (2 * (Dv - clv) + F + 5) c "pyLoop2" "pyLoop2"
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
  exact gPyLoop2At_value (Dv - clv) F c2 _ _ _ _ _ Dv clv mdv x0v
    (vKK _) (vDW _) (vcl _) (vmd _) (vx0 _) (by omega)

/-! ## §5 Controls -/

/-- CONTROL — **PAST THE FUEL THE CLAUSE READS `0`, IT DOES NOT FAIL.**  `evalF`'s `.app` arm at
zero fuel returns `0`, so an `ensures` citing a recursive define at insufficient fuel is not an
error — it is a DIFFERENT, silently satisfiable clause.  That is why §3/§4 carry `2*k + F + …` and
never a numeral. -/
theorem pyLoop2At_at_zero_fuel_reads_zero (c : Ctx) (args : List SExpr) :
    SExpr.evalF gDefs 0 c (SExpr.app "pyLoop2At" args) = 0 := by
  simp only [SExpr.evalF]

/-- CONTROL — **THE TRIP-COUNT HYPOTHESIS IS TIGHT AT THE ARTIFACT'S OWN TRIP COUNT.**  §3 needs
`clv + kv ≤ Dv`; at `kv = D - cl` that is `cl ≤ cl`, with nothing to spare.  So the lemma could not
have been proved for even one more trip, and `gLoop2`'s loop bound is the largest it admits. -/
theorem trip_count_hypothesis_is_tight (Dv clv : Nat) (hcl : clv ≤ Dv) :
    clv + (Dv - clv) ≤ Dv ∧ ¬ (clv + (Dv - clv + 1) ≤ Dv) := by
  refine ⟨by omega, by omega⟩

/-- ANTI-VACUITY — **THE `.prog`'s OWN LOOP BOUND MEETS §3's HYPOTHESIS.**  `gLoop2`'s `requires`
gives `2 ≤ cl ∧ cl ≤ D`, and its `for` runs `D - cl` trips; that is exactly the admissible count.

AND ONLY THE SECOND CONJUNCT IS SPENT HERE: `cl ≤ D` alone makes the trip count admissible, so
`2 ≤ cl` is doing its work elsewhere (the state column's band arithmetic, `l2_band_mono`), not in
the value column.  The binder is kept for faithfulness to the block and marked unused. -/
theorem gLoop2_trip_count_is_admissible (D cl : Nat) (_hcl : 2 ≤ cl) (hclD : cl ≤ D) :
    cl + (D - cl) ≤ D := by omega

end FormalRV.Audit.Gidney2025.Loop2LoopValue
