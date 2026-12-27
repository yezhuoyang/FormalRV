import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.OnePrime.SpecLemmas

/-!
# Gidney2025 resource proof: `gOnePrime`, the ledger and the three lines

`gOnePrime` is six calls: its ledger adds the six welded columns in the nesting `Grover.cost_seq`
produces (`onePrimeCost`); the two `.lit`-pinned columns are reopened at general arguments
(`gLoop3_elab_cost_gen`, `gUnloop3_elab_cost_gen`) and the circuit half follows
(`gOnePrime_elab_cost`). Then the three `OnePrime` lines off the parse
(`toffOnePrime_app_value`, `measOnePrime_app_value`, `cliffOnePrime_app_value`).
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

/-! ### §31c The ledger, the two `.lit`-pinned columns re-opened, and the circuit half -/

/-- `gOnePrime` is six calls and nothing else.  The ledger is the six welded columns added in
    the order the `⨾` spine runs them, in exactly the nesting `Grover.cost_seq` produces, so the
    last step of the circuit half is `rfl` and not an associativity rewrite. -/
def onePrimeCost (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                  pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat) : Cost :=
  l1Total W1v w1v mv Dv t1v tanf
    + (l2Total Dv clv pm1v
      + (l3Total w3v W3av W3bv eLv t3cv pmodv tanf
        + (l4Total w4v W4v eFv trv t4v tanf tbar
          + (u3Total w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar
            + u2Total Dv clv pm1v))))

/-- §23d's deliberate narrowing, re-opened.  `gLoop3_elab_cost` is stated at `.lit` arguments;
    `gOnePrime` calls it at `.var`s and at an array read.  `elab_call_lit_args` is exactly the
    bridge, and only the six arguments that move a key carry a value hypothesis. -/
theorem gLoop3_elab_cost_gen {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb)) (hw : 1 ≤ w3v)
    (h0 : a0.eval eenv aenv = w3v) (h1 : a1.eval eenv aenv = W3av)
    (h2 : a2.eval eenv aenv = W3bv) (h3 : a3.eval eenv aenv = e + 1)
    (h4 : a4.eval eenv aenv = mdv) (h10 : a10.eval eenv aenv = tv) :
    (elabAt gGadgets aenv (f + 53) eenv
        (Circ.call "gLoop3" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] mm)).costN?
          0 lenv aenv
      = some (l3Total w3v W3av W3bv e tv mdv tb) := by
  obtain ⟨d, hfind, _⟩ := gLoop3_defines
  rw [show f + 53 = (f + 52) + 1 from rfl, elab_call_lit_args hfind _ hm]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h10]
  exact gLoop3_elab_cost eenv lenv f mm hm w3v W3av W3bv e mdv _ _ _ _ _ tv _ _ tb haenv hw

/-- §30d's deliberate narrowing, re-opened — same bridge, fifteen arguments, six of them
    load-bearing (`w3`, `W3a`, `W3b`, `ell`, `Pmod[i]`, and the `offL3b` and `offL3c` offsets). -/
theorem gUnloop3_elab_cost_gen {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : GExpr)
    (mm : MapExpr) (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv vCv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar)) (hw : 1 ≤ w3v)
    (h0 : a0.eval eenv aenv = w3v) (h1 : a1.eval eenv aenv = W3av)
    (h2 : a2.eval eenv aenv = W3bv) (h3 : a3.eval eenv aenv = e + 1)
    (h4 : a4.eval eenv aenv = mdv) (h10 : a10.eval eenv aenv = tv)
    (h11 : a11.eval eenv aenv = vCv) (hf1 : 1 ≤ f) :
    (elabAt gGadgets aenv (f + 51) eenv
        (Circ.call "gUnloop3"
          [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] mm)).costN?
            0 lenv aenv
      = some (u3Total w3v W3av W3bv e mdv tv vCv tanf tbar) := by
  obtain ⟨d, hfind, _⟩ := gUnloop3_defines
  rw [show f + 51 = (f + 50) + 1 from rfl, elab_call_lit_args hfind _ hm]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h10, h11]
  exact gUnloop3_elab_cost eenv lenv (f + 4) mm hm w3v W3av W3bv e mdv _ _ _ _ _ tv vCv _ _ _
    tanf tbar hanf hbar hw (by omega)

set_option maxHeartbeats 2000000 in
/-- **`gOnePrime`'s circuit half** — six calls, six welded columns, at abstract widths and
    two real tables.

The fuel floor is computed from the parse.  Writing `F₀` for the fuel at the call, the call peel
puts the body at `F₀−1`; the body is a right-nested six-statement `⨾` spine, so `Circ.instantiate`'s
`.seq` arm puts `gLoop1` at `F₀−2`, `gLoop2` at `F₀−3`, `gLoop3` at `F₀−4`, `gLoop4` at `F₀−5`, and
the last two — `gUnloop3` and `gUnloop2` — both at `F₀−6` (they are the two children of the same
innermost `.seq`).  The six demands are `23`, `25`, `40`, `38`, `51`, `25`, so the six floors are
`25`, `28`, `44`, `43`, **`57`**, `31`.  The maximum is `gUnloop3`'s — not the first statement's
and not the last's — and `F₀ = 57` is that maximum. -/
theorem gOnePrime_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv : Nat)
    (pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hW1 : (GExpr.var "W1").eval eenv aenv = W1v)
    (hw1 : (GExpr.var "w1").eval eenv aenv = w1v)
    (hmv : (GExpr.var "m").eval eenv aenv = mv)
    (hDv : (GExpr.var "D").eval eenv aenv = Dv)
    (hcl : (GExpr.var "cl").eval eenv aenv = clv)
    (hw3 : (GExpr.var "w3").eval eenv aenv = w3v)
    (hWA : (GExpr.var "W3a").eval eenv aenv = W3av)
    (hWB : (GExpr.var "W3b").eval eenv aenv = W3bv)
    (hell : (GExpr.var "ell").eval eenv aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval eenv aenv = w4v)
    (hW4 : (GExpr.var "W4").eval eenv aenv = W4v)
    (hfv : (GExpr.var "f").eval eenv aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval eenv aenv = trv)
    (hpm1 : (GExpr.idx "Pm1" iE).eval eenv aenv = pm1v)
    (hpmod : (GExpr.idx "Pmod" iE).eval eenv aenv = pmodv)
    (ht1 : (GExpr.add (GExpr.mul iE (GExpr.var "primeStride")) (GExpr.var "offL1")).eval
             eenv aenv = t1v)
    (ht3c : (GExpr.add (GExpr.mul iE (GExpr.var "primeStride")) (GExpr.var "offL3c")).eval
             eenv aenv = t3cv)
    (ht3b : (GExpr.add (GExpr.mul iE (GExpr.var "primeStride")) (GExpr.var "offL3b")).eval
             eenv aenv = t3bv)
    (ht4 : (GExpr.add (GExpr.mul iE (GExpr.var "primeStride")) (GExpr.var "offL4")).eval
             eenv aenv = t4v)
    (hw1p : 1 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v)
    (hf1 : 1 ≤ f) :
    (elabAt gGadgets aenv (f + 57) eenv
        (Circ.call "gOnePrime" [iE, cbE] mm)).costN? 0 lenv aenv
      = some (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                pm1v pmodv t1v t3cv t3bv t4v tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gOnePrime_defines
  have hsub : d.body.substE
      (d.params.zip ([iE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = onePrimeBody (.lit (iE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact onePrimeBody_substE _ _
  rw [show f + 57 = (f + 56) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 56) eenv hfind [iE, cbE] hm, hsub]
  simp only [onePrimeBody]
  exact FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gLoop1_elab_cost eenv lenv (f + 31) _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      W1v w1v mv Dv t1v tanf hanf hW1 hw1 hmv hDv (by simpa [nexpr_eval] using! ht1) hw1p hD2)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gLoop2_elab_cost eenv lenv (f + 29) _ _ _ _ _ MapExpr.idM rfl Dv clv pm1v
        hDv hcl (by simpa [nexpr_eval] using! hpm1) hcl2)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (gLoop3_elab_cost_gen eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
          w3v W3av W3bv eLv pmodv t3cv tanf hanf hw3p hw3 hWA hWB hell
          (by simpa [nexpr_eval] using! hpmod) (by simpa [nexpr_eval] using! ht3c))
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          -- The source call receives `f + 52`; the existing loop proof needs 38 levels.
          (gLoop4_elab_cost eenv lenv (f + 14) _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
            w4v W4v eFv trv t4v tanf tbar hanf hbar hw4 hW4 hfv htr
            (by simpa [nexpr_eval] using! ht4) hw4p)
          (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
            (gUnloop3_elab_cost_gen eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
              w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar hanf hbar hw3p hw3 hWA hWB hell
              (by simpa [nexpr_eval] using! hpmod) (by simpa [nexpr_eval] using! ht3b)
              (by simpa [nexpr_eval] using! ht3c) hf1)
            (gUnloop2_elab_cost eenv lenv (f + 26) _ _ _ _ _ MapExpr.idM rfl Dv clv pm1v
              hDv hcl (by simpa [nexpr_eval] using! hpm1) hcl2)))))

/-! ### §31d The three `OnePrime` lines, off the parse -/

theorem gToffOnePrime_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffOnePrime") = some ("toffOnePrime", d)
      ∧ d.params = ["i"]
      ∧ d.body =
          SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.app "toffL1" [.var "W1", .var "w1", .var "D"])
                    (SExpr.app "toffL2" [.var "D", .var "cl"]))
                  (SExpr.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
                (SExpr.app "toffL4" [.var "w4", .var "W4", .var "f"]))
              (SExpr.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
            (SExpr.app "toffU2" [.var "D", .var "cl"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasOnePrime_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measOnePrime") = some ("measOnePrime", d)
      ∧ d.params = ["i"]
      ∧ d.body =
          SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.app "measL1" [.var "W1", .var "w1", .var "D"])
                    (SExpr.app "toffL2" [.var "D", .var "cl"]))
                  (SExpr.app "measL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
                (SExpr.app "measL4" [.var "w4", .var "W4", .var "f"]))
              (SExpr.app "measU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
            (SExpr.app "toffU2" [.var "D", .var "cl"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- **The spec reads `pAt(i)`; the circuit reads `Pmod[i]` and `Pm1[i]`.**  The `define` below
    names `pAt(i)` in four places and never touches either array.  What ties the two together is
    `gOnePrime`'s own `requires`, conjuncts 4 and 5 (`Pmod[i] = pAt(i)`, `Pm1[i] = pAt(i) - 1`) —
    which is why those two arrive as hypotheses of the weld and not as a definition of ours. -/
theorem gCliffOnePrime_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffOnePrime") = some ("cliffOnePrime", d)
      ∧ d.params = ["i"]
      ∧ d.body =
          SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.app "cliffL1"
                      [.var "W1", .var "w1", .var "m", .var "D",
                       SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL1")])
                    (SExpr.app "cliffL2"
                      [.var "D", .var "cl",
                       SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)]))
                  (SExpr.app "cliffL3"
                    [.var "w3", .var "W3a", .var "W3b", .var "ell",
                     SExpr.app "pAt" [.var "i"],
                     SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3c")]))
                (SExpr.app "cliffL4"
                  [.var "w4", .var "W4", .var "f", .var "trunc",
                   SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL4")]))
              (SExpr.app "cliffU3"
                [.var "w3", .var "W3a", .var "W3b", .var "ell",
                 SExpr.app "pAt" [.var "i"],
                 SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3b"),
                 SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3a"),
                 SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3c")]))
            (SExpr.app "cliffU2"
              [.var "D", .var "cl", SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)]) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- `toffOnePrime(i)` does not read `i`.  Six `define` calls, all of them at program `param`s,
    so this line is the same number for every prime — which is exactly what makes `toffApprox`'s
    `Σ i < nP` collapse to a product later. -/
theorem toffOnePrime_app_value (F : Nat) (c : Ctx) (iE : SExpr)
    (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv : Nat)
    (pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat)
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (hD1 : 1 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "toffOnePrime" [iE])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             pm1v pmodv t1v t3cv t3bv t4v tanf tbar).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffOnePrime_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "toffOnePrime" "toffOnePrime" [iE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["i"].zip ([iE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hw1
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hfv
  have e1 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffL1" [.var "W1", .var "w1", .var "D"])
      = (((l1Total W1v w1v mv Dv t1v tanf).toff : ℕ) : ℂ) := by
    rw [l1Total_toff_eq W1v w1v mv Dv t1v tanf hD1]
    exact toffL1_app_value (F + 2) c1 _ _ _ W1v w1v Dv (by rw [evalF_var_any, hW1'])
      (by rw [evalF_var_any, hw1']) (by rw [evalF_var_any, hDv']) hD1
  have e2 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffL2" [.var "D", .var "cl"])
      = (((l2Total Dv clv pm1v).toff : ℕ) : ℂ) :=
    toffL2_app_value (F + 2) c1 _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hcl2 hclD
  have e3 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((l3Total w3v W3av W3bv eLv t3cv pmodv tanf).toff : ℕ) : ℂ) :=
    toffL3_app_value (F + 1) c1 _ _ _ _ w3v W3av W3bv eLv t3cv pmodv tanf
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) hWa
  have e4 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "toffL4" [.var "w4", .var "W4", .var "f"])
      = (((l4Total w4v W4v eFv trv t4v tanf tbar).toff : ℕ) : ℂ) := by
    rw [l4Total_toff_eq w4v W4v eFv trv t4v tanf tbar]
    exact toffL4_app_value F c1 _ _ _ w4v W4v (eFv + 1) (by rw [evalF_var_any, hw4'])
      (by rw [evalF_var_any, hW4']) (by rw [evalF_var_any, hfv'])
  have e5 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((u3Total w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar).toff : ℕ) : ℂ) :=
    toffU3_app_value F c1 _ _ _ _ w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) hWa
  have e6 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffU2" [.var "D", .var "cl"])
      = (((u2Total Dv clv pm1v).toff : ℕ) : ℂ) :=
    toffU2_app_value (F + 2) c1 _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hcl2 hclD
  rw [evalF_add_nat gDefs (F + 4) c1 _ _ _ _
      (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
        (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
          (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
            (evalF_add_nat gDefs (F + 4) c1 _ _ _ _ e1 e2) e3) e4) e5) e6]
  congr 1
  simp only [onePrimeCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]
  omega

set_option maxHeartbeats 1000000 in
/-- `measOnePrime(i)` — the same shape, and the `gLoop2`/`gUnloop2` slots read `toffL2`/
    `toffU2`, not a `measL2`.  That is the artifact's own line: both blocks measure exactly once
    per Toffoli, so `Gidney2025.prog:587` and `:591` already write their `meas:` as `toffL2` /
    `toffU2`, and `l2Total`'s `.meas` field is definitionally the same `Σ`. -/
theorem measOnePrime_app_value (F : Nat) (c : Ctx) (iE : SExpr)
    (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv : Nat)
    (pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat)
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (hD1 : 1 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "measOnePrime" [iE])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             pm1v pmodv t1v t3cv t3bv t4v tanf tbar).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasOnePrime_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "measOnePrime" "measOnePrime" [iE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["i"].zip ([iE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hw1
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hfv
  have e1 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "measL1" [.var "W1", .var "w1", .var "D"])
      = (((l1Total W1v w1v mv Dv t1v tanf).meas : ℕ) : ℂ) := by
    rw [l1Total_meas_eq W1v w1v mv Dv t1v tanf hD1]
    exact measL1_app_value (F + 2) c1 _ _ _ W1v w1v Dv (by rw [evalF_var_any, hW1'])
      (by rw [evalF_var_any, hw1']) (by rw [evalF_var_any, hDv']) hD1
  have e2 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffL2" [.var "D", .var "cl"])
      = (((l2Total Dv clv pm1v).meas : ℕ) : ℂ) :=
    toffL2_app_value (F + 2) c1 _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hcl2 hclD
  have e3 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "measL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((l3Total w3v W3av W3bv eLv t3cv pmodv tanf).meas : ℕ) : ℂ) :=
    measL3_app_value (F + 1) c1 _ _ _ _ w3v W3av W3bv eLv t3cv pmodv tanf
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) hWa
  have e4 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "measL4" [.var "w4", .var "W4", .var "f"])
      = (((l4Total w4v W4v eFv trv t4v tanf tbar).meas : ℕ) : ℂ) := by
    rw [l4Total_meas_eq w4v W4v eFv trv t4v tanf tbar]
    exact measL4_app_value F c1 _ _ _ w4v W4v (eFv + 1) (by rw [evalF_var_any, hw4'])
      (by rw [evalF_var_any, hW4']) (by rw [evalF_var_any, hfv'])
  have e5 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "measU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((u3Total w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar).meas : ℕ) : ℂ) :=
    measU3_app_value F c1 _ _ _ _ w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) hWa
  have e6 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffU2" [.var "D", .var "cl"])
      = (((u2Total Dv clv pm1v).meas : ℕ) : ℂ) :=
    toffU2_app_value (F + 2) c1 _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hcl2 hclD
  rw [evalF_add_nat gDefs (F + 4) c1 _ _ _ _
      (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
        (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
          (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
            (evalF_add_nat gDefs (F + 4) c1 _ _ _ _ e1 e2) e3) e4) e5) e6]
  congr 1
  simp only [onePrimeCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]
  omega

theorem pAtN_ge_two (i : Nat) : 2 ≤ pAtN i := by
  simp only [pAtN]; split_ifs <;> norm_num

set_option maxHeartbeats 4000000 in
/-- `cliffOnePrime(i)` — the only one of the three that reads `i`, and it reads it seven
    times: four `pAt(i)`s and three `i*primeStride + off…` cube offsets.

**The two array values arrive as equations against `pAt(i)`, not as definitions.**  `hpm1` and
`hpmod` are `gOnePrime`'s own `requires` conjuncts 5 and 4 written out.  Without them this line
would be about `pAt(i)` and the circuit half about `Pm1[i]`/`Pmod[i]`, and the two would never
meet — which is precisely the gap the artifact's `requires` exists to close. -/
theorem cliffOnePrime_app_value (F : Nat) (c : Ctx) (iE : SExpr)
    (iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv : Nat)
    (psv o1v o3av o3bv o3cv o4v pm1v pmodv : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hi : SExpr.evalF gDefs (F + 6) c iE = ((iv : ℕ) : ℂ))
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hmv : c.lookupVar "m" = ((mv : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (htr : c.lookupVar "trunc" = ((trv : ℕ) : ℂ))
    (hps : c.lookupVar "primeStride" = ((psv : ℕ) : ℂ))
    (ho1 : c.lookupVar "offL1" = ((o1v : ℕ) : ℂ))
    (ho3a : c.lookupVar "offL3a" = ((o3av : ℕ) : ℂ))
    (ho3b : c.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ))
    (ho3c : c.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ))
    (ho4 : c.lookupVar "offL4" = ((o4v : ℕ) : ℂ))
    (pr : Nat → Nat) (hPm : ∀ n, c.lookupArr "Pmod" n = ((pr n : ℕ) : ℂ)) (hp2 : 2 ≤ pr iv)
    (hpm1 : pm1v = pr iv - 1) (hpmod : pmodv = pr iv)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hmdlt : pm1v < 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SExpr.evalF gDefs (F + 7) c (SExpr.app "cliffOnePrime" [iE])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             pm1v pmodv (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
             (iv * psv + o4v) tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffOnePrime_lookup
  rw [show F + 7 = (F + 6) + 1 from rfl,
      evalF_app_any gDefs (F + 6) c "cliffOnePrime" "cliffOnePrime" [iE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["i"].zip ([iE].map (fun a => SExpr.evalF gDefs (F + 6) c a))) ++ c.vars } with hc1
  have hi' : c1.lookupVar "i" = ((iv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hi]
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hw1
  have hmv' : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hmv
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using! hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hfv
  have htr' : c1.lookupVar "trunc" = ((trv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! htr
  have hps' : c1.lookupVar "primeStride" = ((psv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! hps
  have ho1' : c1.lookupVar "offL1" = ((o1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! ho1
  have ho3a' : c1.lookupVar "offL3a" = ((o3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! ho3a
  have ho3b' : c1.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! ho3b
  have ho3c' : c1.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! ho3c
  have ho4' : c1.lookupVar "offL4" = ((o4v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using! ho4
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  -- the four `pAt(i)` reads and the four cube offsets, each once
  have hpat : SExpr.evalF gDefs (F + 5) c1 (SExpr.app "pAt" [.var "i"])
      = ((pr iv : ℕ) : ℂ) :=
    pAt_app_value (F + 3) c1 _ iv (by rw [evalF_var_any, hi']) pr (by rw [hc1]; exact hPm)
  have hpatm1 : SExpr.evalF gDefs (F + 5) c1
      (SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)) = ((pm1v : ℕ) : ℂ) := by
    rw [hpm1]
    exact evalF_sub_nat gDefs (F + 5) c1 _ _ (pr iv) 1 (by omega)
      hpat (evalF_lit_any _ _ _ _)
  have hoff : ∀ (nm : String) (ov : Nat), c1.lookupVar nm = ((ov : ℕ) : ℂ) →
      SExpr.evalF gDefs (F + 5) c1
        (SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var nm))
        = ((iv * psv + ov : ℕ) : ℂ) := by
    intro nm ov hov
    exact evalF_add_nat gDefs (F + 5) c1 _ _ (iv * psv) ov
      (evalF_mul_nat gDefs (F + 5) c1 _ _ iv psv (by rw [evalF_var_any, hi'])
        (by rw [evalF_var_any, hps']))
      (by rw [evalF_var_any, hov])
  have e1 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffL1"
        [.var "W1", .var "w1", .var "m", .var "D",
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL1")])
      = (((l1Total W1v w1v mv Dv (iv * psv + o1v) tanf).cliff : ℕ) : ℂ) :=
    cliffL1_app_value (F + 1) c1 _ _ _ _ _ W1v w1v mv Dv (iv * psv + o1v) tanf hanf1
      (by rw [evalF_var_any, hW1']) (by rw [evalF_var_any, hw1'])
      (by rw [evalF_var_any, hmv']) (by rw [evalF_var_any, hDv'])
      (hoff "offL1" o1v ho1') hD2 hm2
  have e2 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffL2"
        [.var "D", .var "cl", SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)])
      = (((l2Total Dv clv pm1v).cliff : ℕ) : ℂ) :=
    cliffL2_app_value (F + 1) c1 _ _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hpatm1 hcl2 hclD hmdlt
  have e3 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffL3"
        [.var "w3", .var "W3a", .var "W3b", .var "ell", SExpr.app "pAt" [.var "i"],
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3c")])
      = (((l3Total w3v W3av W3bv eLv (iv * psv + o3cv) pmodv tanf).cliff : ℕ) : ℂ) := by
    refine cliffL3_app_value F c1 _ _ _ _ _ _ w3v W3av W3bv eLv pmodv (iv * psv + o3cv) tanf
      hanf1 (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) ?_
      (hoff "offL3c" o3cv ho3c') hWa
    rw [hpmod]; exact hpat
  have e4 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffL4"
        [.var "w4", .var "W4", .var "f", .var "trunc",
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL4")])
      = (((l4Total w4v W4v eFv trv (iv * psv + o4v) tanf tbar).cliff : ℕ) : ℂ) :=
    cliffL4_app_value F c1 _ _ _ _ _ w4v W4v eFv trv (iv * psv + o4v) tanf tbar hanf1 hbar1
      (by rw [evalF_var_any, hw4']) (by rw [evalF_var_any, hW4'])
      (by rw [evalF_var_any, hfv']) (by rw [evalF_var_any, htr'])
      (hoff "offL4" o4v ho4')
  have e5 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffU3"
        [.var "w3", .var "W3a", .var "W3b", .var "ell", SExpr.app "pAt" [.var "i"],
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3b"),
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3a"),
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3c")])
      = (((u3Total w3v W3av W3bv eLv pmodv (iv * psv + o3bv) (iv * psv + o3cv)
             tanf tbar).cliff : ℕ) : ℂ) := by
    refine cliffU3_app_value F c1 _ _ _ _ _ _ _ _ w3v W3av W3bv eLv pmodv (iv * psv + o3bv)
      (iv * psv + o3av) (iv * psv + o3cv) tanf tbar hanf1 hbar1
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) ?_
      (hoff "offL3b" o3bv ho3b') (hoff "offL3a" o3av ho3a') (hoff "offL3c" o3cv ho3c') hWa hWb
    rw [hpmod]; exact hpat
  have e6 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffU2"
        [.var "D", .var "cl", SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)])
      = (((u2Total Dv clv pm1v).cliff : ℕ) : ℂ) :=
    cliffU2_app_value (F + 1) c1 _ _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hpatm1 hcl2 hclD hmdlt
  rw [evalF_add_nat gDefs (F + 6) c1 _ _ _ _
      (evalF_add_nat gDefs (F + 6) c1 _ _ _ _
        (evalF_add_nat gDefs (F + 6) c1 _ _ _ _
          (evalF_add_nat gDefs (F + 6) c1 _ _ _ _
            (evalF_add_nat gDefs (F + 6) c1 _ _ _ _ e1 e2) e3) e4) e5) e6]
  congr 1
  simp only [onePrimeCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]
  omega

end FormalRV.Audit.Gidney2025.ResourceProof
