import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Program
import FormalRV.Audit.AliceBob.Semantic.Approx.Lower
import FormalRV.Audit.AliceBob.Semantic.Top.TopProgram
import FormalRV.Audit.AliceBob.Semantic.Validation.PointSuccess
import FormalRV.Audit.AliceBob.Resource.Logical.PaperModel

/-!
# The Toffoli count of the authored Alice & Bob program

`AliceBob.prog` is `Gidney2025.prog` with the exponent's reduction and its inverse on a window
(`abReduce`, `abUnreduce`: Gidney2025's `gLoop2Step` and `gUnloop2Step` at `n = cl`, `D - cl`
times), two register swaps in the body of one prime (`abOnePrime`), and the loop over the primes
and the approximate modular exponentiation under this program's names (`abPrimes`,
`abApproxModexp`). This module prices the parsed calls of those five gadgets and the parsed
program `abProgC` at every parameter point, in the program's own gadget table `abGadgets`, and
evaluates the Toffoli field at the paper's RSA-2048 point.

Every gadget taken from `Gidney2025.prog` is priced by Gidney2025's lemma
(`Gidney2025/Resource/Logical/Gadgets`): its call elaborates in `abGadgets` as in Gidney2025's
table (`ab_g25_elab`, `g25_call_elab`). The module follows `Zhou2025/Resource/Logical/ToffoliCount`
(a parsed driver priced over imported gadgets) and, for the ledgers and the fuel floors,
Gidney2025's `Gadgets/OnePrime/Ledger`, `Gadgets/Approx` and `Gadgets/Program`.

What is proved:

* each parsed call prices to its ledger (`abReduce_elab_cost`, `abUnreduce_elab_cost`,
  `abOnePrime_elab_cost`, `abPrimes_elab_cost`, `abApproxModexp_elab_cost`) and the parsed program
  to `abTopCost` (`alicebob_elab_cost`);
* the Toffoli field of each ledger is the row's `define`, written over `ℕ`: `abToffReduce(D, cl)`
  (`abReduceCost_toff`, `abUnreduceCost_toff`), `abToffOnePrime()` (`abOnePrimeCost_toff`),
  `P*abToffOnePrime()` (`abPrimesCost_toff`), `abToffApprox(P)` (`abApproxCost_toff`) and
  `abToffApprox(P) + toffQft(mx, gradBits) + toffQft(my, gradBits)` (`abTopCost_toff`); the `t`
  field is seven times the Toffoli field, plus one at the top when `3 ≤ gradBits`, and the `rot`
  field is `0`, at the top `gradBits - 3`, as the rows state (`abTopCost_t`, `abTopCost_rot`);
  `ResourceRows` evaluates the parsed `resource` clauses of the six rows to these fields;
* at the paper's point the program has 824,213,094 Toffoli gates, 824,182,422 of them the
  oracle's and 30,672 the two Fourier readouts' (`toffoli_at_point`,
  `alicebob_toffoli_at_point`, `oracle_toffoli_at_point`), also at the environment and the
  arrays of `Semantic/Validation` (`alicebob_toffoli_at_paper_point`); the oracle's count is the
  paper's rows with every correction applied, 820,036,008, plus 183 a prime
  (`oracle_against_paper`).

These count Toffoli gates of the logical source as written. They are not a count of the magic
states a compiled schedule consumes, nor a physical estimate. No `sorry`, no `axiom`, no
`native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.AliceBob.ResourceCount

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq cost_call_forRange_const)
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.Audit.AliceBob.Semantic
open FormalRV.Audit.AliceBob.Semantic.OnePrime (g25_call_elab abOnePrime_defines abOnePrimeBody
  abOnePrimeBody_substE parkCall)
open FormalRV.Audit.AliceBob.Semantic.Primes (abPrimes_defines abPrimesBody abPrimesBody_substE
  abStepCall)
open FormalRV.Audit.AliceBob.Semantic.Approx (abApproxModexp_defines abApproxBody
  abApproxBody_substE)
open FormalRV.Audit.AliceBob.Semantic.Top (abProgC abProgC_eq)

/-! ## The reduction of the exponent and its inverse -/

/-- The parsed `abReduce` is one loop of `D - cl` calls of `gLoop2Step` at `n = cl`. -/
theorem abReduce_defines :
    ∃ d : GadgetDef, GadgetEnv.find abGadgets "abReduce" = some d
      ∧ d.params = ["D", "cl", "modulus", "dlogBase", "cb"]
      ∧ d.body =
          Circ.forRange "u" (.lit 0) (GExpr.sub (.var "D") (.var "cl"))
            (Circ.call "gLoop2Step"
              [.var "cl", .var "cl", .var "modulus",
               GExpr.add (.var "dlogBase")
                 (GExpr.mul (.lit 3)
                   (GExpr.sub (GExpr.sub (GExpr.sub (.var "D") (.lit 1)) (.var "u")) (.var "cl"))),
               GExpr.add (.var "cb")
                 (GExpr.mul (.var "u") (GExpr.sub (GExpr.mul (.lit 2) (.var "cl")) (.lit 1)))]
              MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

/-- The parsed `abUnreduce` is one loop of `D - cl` calls of `gUnloop2Step` at `n = cl`. -/
theorem abUnreduce_defines :
    ∃ d : GadgetDef, GadgetEnv.find abGadgets "abUnreduce" = some d
      ∧ d.params = ["D", "cl", "modulus", "dlogBase", "cb"]
      ∧ d.body =
          Circ.forRange "u" (.lit 0) (GExpr.sub (.var "D") (.var "cl"))
            (Circ.call "gUnloop2Step"
              [.var "cl", .var "cl", .var "modulus",
               GExpr.add (.var "dlogBase") (GExpr.mul (.lit 3) (.var "u")),
               GExpr.add (.var "cb")
                 (GExpr.mul (.var "u") (GExpr.sub (GExpr.mul (.lit 2) (.var "cl")) (.lit 1)))]
              MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

/-- One trip of `abReduce`: `gLoop2Step` at `n = cl`, which subtracts the modulus on `cl + 1`
qubits and adds it back on `cl`. -/
def reduceStepCost (cl md : Nat) : Cost :=
  loop2StepCost (cl - 2) (popCount (2 ^ (cl + 1) - md) (cl + 1)) (popCount md cl)

/-- One trip of `abUnreduce`: `gUnloop2Step` at `n = cl`. -/
def unreduceStepCost (cl md : Nat) : Cost :=
  loop2StepCost (cl - 2) (popCount (2 ^ cl - md) cl) (popCount md (cl + 1))

/-- `abReduce` is `D - cl` equal trips. -/
def abReduceCost (D cl md : Nat) : Cost :=
  { t := (D - cl) * (reduceStepCost cl md).t, toff := (D - cl) * (reduceStepCost cl md).toff
    cliff := (D - cl) * (reduceStepCost cl md).cliff, rot := (D - cl) * (reduceStepCost cl md).rot
    meas := (D - cl) * (reduceStepCost cl md).meas }

/-- `abUnreduce` is `D - cl` equal trips. -/
def abUnreduceCost (D cl md : Nat) : Cost :=
  { t := (D - cl) * (unreduceStepCost cl md).t, toff := (D - cl) * (unreduceStepCost cl md).toff
    cliff := (D - cl) * (unreduceStepCost cl md).cliff
    rot := (D - cl) * (unreduceStepCost cl md).rot
    meas := (D - cl) * (unreduceStepCost cl md).meas }

set_option maxHeartbeats 1000000 in
/-- **The parsed call `abReduce(D, cl, modulus, dlogBase, cb)` prices to `abReduceCost`**, at
every argument with `2 ≤ cl`: each trip is Gidney2025's `gLoop2Step` at `n = cl`. -/
theorem abReduce_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (Dv clv mdv : Nat)
    (hDE : DE.eval eenv aenv = Dv) (hclE : clE.eval eenv aenv = clv)
    (hmdE : mdE.eval eenv aenv = mdv) (hcl2 : 2 ≤ clv) :
    (elabAt abGadgets aenv (f + 25) eenv
        (Circ.call "abReduce" [DE, clE, mdE, dbE, cbE] m)).costN? 0 lenv aenv
      = some (abReduceCost Dv clv mdv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := abReduce_defines
  obtain ⟨j, rfl⟩ : ∃ j, clv = j + 2 := ⟨clv - 2, by omega⟩
  have hsub : d.body.substE (d.params.zip
      ([DE, clE, mdE, dbE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "u" (.lit 0)
          (GExpr.sub (.lit (DE.eval eenv aenv)) (.lit (clE.eval eenv aenv)))
          (Circ.call "gLoop2Step"
            [.lit (clE.eval eenv aenv), .lit (clE.eval eenv aenv), .lit (mdE.eval eenv aenv),
             GExpr.add (.lit (dbE.eval eenv aenv))
               (GExpr.mul (.lit 3)
                 (GExpr.sub (GExpr.sub (GExpr.sub (.lit (DE.eval eenv aenv)) (.lit 1)) (.var "u"))
                   (.lit (clE.eval eenv aenv)))),
             GExpr.add (.lit (cbE.eval eenv aenv))
               (GExpr.mul (.var "u")
                 (GExpr.sub (GExpr.mul (.lit 2) (.lit (clE.eval eenv aenv))) (.lit 1)))]
            MapExpr.idM) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_const eenv lenv (f + 23) hfind [DE, clE, mdE, dbE, cbE] hm
    rfl hsub (reduceStepCost (j + 2) mdv) (Dv - (j + 2)) ?_ ?_) rfl
  · show DE.eval eenv aenv - clE.eval eenv aenv - 0 = Dv - (j + 2)
    rw [hDE, hclE]; rfl
  · intro k
    rw [g25_call_elab aenv _ _ "gLoop2Step" (by decide) rfl]
    refine Eq.trans (gLoop2Step_elab_cost (("u", (0 : Nat) + k) :: eenv) lenv f _ _ _ _ _
      MapExpr.idM rfl j (j + 2) mdv ?_ ?_ ?_) ?_
    · show clE.eval eenv aenv = j + 2
      exact hclE
    · show clE.eval eenv aenv = j + 2
      exact hclE
    · show mdE.eval eenv aenv = mdv
      exact hmdE
    · simp only [reduceStepCost, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.mul_one]

set_option maxHeartbeats 1000000 in
/-- **The parsed call `abUnreduce(D, cl, modulus, dlogBase, cb)` prices to `abUnreduceCost`**, at
every argument with `2 ≤ cl`: each trip is Gidney2025's `gUnloop2Step` at `n = cl`. -/
theorem abUnreduce_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (Dv clv mdv : Nat)
    (hDE : DE.eval eenv aenv = Dv) (hclE : clE.eval eenv aenv = clv)
    (hmdE : mdE.eval eenv aenv = mdv) (hcl2 : 2 ≤ clv) :
    (elabAt abGadgets aenv (f + 25) eenv
        (Circ.call "abUnreduce" [DE, clE, mdE, dbE, cbE] m)).costN? 0 lenv aenv
      = some (abUnreduceCost Dv clv mdv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := abUnreduce_defines
  obtain ⟨j, rfl⟩ : ∃ j, clv = j + 2 := ⟨clv - 2, by omega⟩
  have hsub : d.body.substE (d.params.zip
      ([DE, clE, mdE, dbE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "u" (.lit 0)
          (GExpr.sub (.lit (DE.eval eenv aenv)) (.lit (clE.eval eenv aenv)))
          (Circ.call "gUnloop2Step"
            [.lit (clE.eval eenv aenv), .lit (clE.eval eenv aenv), .lit (mdE.eval eenv aenv),
             GExpr.add (.lit (dbE.eval eenv aenv)) (GExpr.mul (.lit 3) (.var "u")),
             GExpr.add (.lit (cbE.eval eenv aenv))
               (GExpr.mul (.var "u")
                 (GExpr.sub (GExpr.mul (.lit 2) (.lit (clE.eval eenv aenv))) (.lit 1)))]
            MapExpr.idM) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_const eenv lenv (f + 23) hfind [DE, clE, mdE, dbE, cbE] hm
    rfl hsub (unreduceStepCost (j + 2) mdv) (Dv - (j + 2)) ?_ ?_) rfl
  · show DE.eval eenv aenv - clE.eval eenv aenv - 0 = Dv - (j + 2)
    rw [hDE, hclE]; rfl
  · intro k
    rw [g25_call_elab aenv _ _ "gUnloop2Step" (by decide) rfl]
    refine Eq.trans (gUnloop2Step_elab_cost (("u", (0 : Nat) + k) :: eenv) lenv f _ _ _ _ _
      MapExpr.idM rfl j (j + 2) mdv ?_ ?_ ?_) ?_
    · show clE.eval eenv aenv = j + 2
      exact hclE
    · show clE.eval eenv aenv = j + 2
      exact hclE
    · show mdE.eval eenv aenv = mdv
      exact hmdE
    · simp only [unreduceStepCost, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.mul_one]

/-! ## The program's parameters, under loop binders -/

/-- The program-level names the ledgers read; no loop of the source binds one of them. -/
def paramNames : List String :=
  ["P", "m", "maskBits", "W1", "w1", "D", "cl", "w3", "W3a", "W3b", "ell", "w4", "W4", "f",
    "trunc", "primeStride", "offL1", "offL3b", "offL3c", "offL4", "mx", "my", "gradBits"]

/-- The environment reads the values `v` at the program's parameters. -/
def Reads (env : VarEnv) (aenv : ArrEnv) (v : String → Nat) : Prop :=
  ∀ s ∈ paramNames, (GExpr.var s).eval env aenv = v s

/-- A loop binder that is not a parameter leaves the parameters' values. -/
theorem Reads.under {env : VarEnv} {aenv : ArrEnv} {v : String → Nat} (h : Reads env aenv v)
    (b : String) (x : Nat) (hb : b ∉ paramNames := by decide) :
    Reads ((b, x) :: env) aenv v := by
  intro s hs
  have hne : (b == s) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; exact hb hs
  rw [eval_var_cons s b hne x env aenv]
  exact h s hs

/-! ## One prime -/

/-- `abOnePrime` is eight calls: Gidney2025's first loop, the reduction, a swap of three CNOT
gates, the third and fourth loops, the inverse of the third, the swap again and the inverse
reduction, in the nesting of the body's `⨾` spine. `iv` is the prime's index, `pm1v` and `pmodv`
the values of `Pm1[i]` and `Pmod[i]`. -/
def abOnePrimeCost (v : String → Nat) (tanf tbar : Nat → Nat) (iv pm1v pmodv : Nat) : Cost :=
  l1Total (v "W1") (v "w1") (v "m") (v "D") (iv * v "primeStride" + v "offL1") tanf
    + (abReduceCost (v "D") (v "cl") pm1v
      + (({ cliff := 3 * 1 } : Cost)
        + (l3Total (v "w3") (v "W3a") (v "W3b") (v "ell" - 1) (iv * v "primeStride" + v "offL3c")
              pmodv tanf
          + (l4Total (v "w4") (v "W4") (v "f" - 1) (v "trunc") (iv * v "primeStride" + v "offL4")
                tanf tbar
            + (u3Total (v "w3") (v "W3a") (v "W3b") (v "ell" - 1) pmodv
                  (iv * v "primeStride" + v "offL3b") (iv * v "primeStride" + v "offL3c") tanf tbar
              + (({ cliff := 3 * 1 } : Cost) + abUnreduceCost (v "D") (v "cl") pm1v))))))

set_option maxHeartbeats 4000000 in
/-- **The parsed call `abOnePrime(i, cb)` prices to `abOnePrimeCost`**, at every parameter point.
The body sits one level under the call and its eight statements one to eight levels under the
body; the floor `f + 59` is the inverse third loop's, at the seventh level. -/
theorem abOnePrime_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (v : String → Nat)
    (tanf tbar : Nat → Nat) (iE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (iv pm1v pmodv : Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hv : Reads eenv aenv v) (hi : iE.eval eenv aenv = iv)
    (hpm1 : (GExpr.idx "Pm1" iE).eval eenv aenv = pm1v)
    (hpmod : (GExpr.idx "Pmod" iE).eval eenv aenv = pmodv)
    (hw1 : 1 ≤ v "w1") (hD : 2 ≤ v "D") (hcl : 2 ≤ v "cl") (hw3 : 1 ≤ v "w3")
    (hell : 1 ≤ v "ell") (hw4 : 2 ≤ v "w4") (hf : 1 ≤ v "f") :
    (elabAt abGadgets aenv (f + 59) eenv
        (Circ.call "abOnePrime" [iE, cbE] mm)).costN? 0 lenv aenv
      = some (abOnePrimeCost v tanf tbar iv pm1v pmodv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := abOnePrime_defines
  have hsub : d.body.substE
      (d.params.zip ([iE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = abOnePrimeBody (.lit (iE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact abOnePrimeBody_substE _ _
  have ht : ∀ s, s ∈ paramNames →
      (GExpr.add (GExpr.mul (.lit (iE.eval eenv aenv)) (GExpr.var "primeStride"))
        (GExpr.var s)).eval eenv aenv = iv * v "primeStride" + v s := by
    intro s hs
    show iE.eval eenv aenv * (GExpr.var "primeStride").eval eenv aenv
        + (GExpr.var s).eval eenv aenv = _
    rw [hi, hv "primeStride" (by decide), hv s hs]
  have hpm1' : (GExpr.idx "Pm1" (.lit (iE.eval eenv aenv))).eval eenv aenv = pm1v := by
    simpa [nexpr_eval] using! hpm1
  have hpmod' : (GExpr.idx "Pmod" (.lit (iE.eval eenv aenv))).eval eenv aenv = pmodv := by
    simpa [nexpr_eval] using! hpmod
  have hellv : (GExpr.var "ell").eval eenv aenv = v "ell" - 1 + 1 := by
    rw [hv "ell" (by decide)]; omega
  have hfv : (GExpr.var "f").eval eenv aenv = v "f" - 1 + 1 := by
    rw [hv "f" (by decide)]; omega
  rw [show f + 59 = (f + 58) + 1 from rfl,
    FormalRV.QParam.elab_call_idM abGadgets aenv (f + 58) eenv hfind [iE, cbE] hm, hsub]
  unfold abOnePrimeBody onePrimeBody parkCall
  dsimp only
  rw [show f + 58 = (f + 57) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [g25_call_elab aenv _ _ "gLoop1" (by decide) rfl, show f + 57 = (f + 33) + 24 from rfl]
    exact gLoop1_elab_cost eenv lenv (f + 33) _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      (v "W1") (v "w1") (v "m") (v "D") _ tanf hanf (hv "W1" (by decide)) (hv "w1" (by decide))
      (hv "m" (by decide)) (hv "D" (by decide)) (ht "offL1" (by decide)) hw1 hD
  rw [show f + 57 = (f + 56) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [show f + 56 = (f + 31) + 25 from rfl]
    exact abReduce_elab_cost eenv lenv (f + 31) _ _ _ _ _ MapExpr.idM rfl (v "D") (v "cl") pm1v
      (hv "D" (by decide)) (hv "cl" (by decide)) hpm1' hcl
  rw [show f + 56 = (f + 55) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [g25_call_elab aenv _ _ "accYSwapG" (by decide) rfl, show f + 55 = (f + 49) + 6 from rfl]
    exact accYSwapG_elab_cost eenv lenv (f + 49) _ _ _ _ _ MapExpr.idM rfl 1 rfl
  rw [show f + 55 = (f + 54) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [g25_call_elab aenv _ _ "gLoop3" (by decide) rfl, show f + 54 = (f + 1) + 53 from rfl]
    exact gLoop3_elab_cost_gen eenv lenv (f + 1) _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      (v "w3") (v "W3a") (v "W3b") (v "ell" - 1) pmodv _ tanf hanf hw3 (hv "w3" (by decide))
      (hv "W3a" (by decide)) (hv "W3b" (by decide)) hellv hpmod' (ht "offL3c" (by decide))
  rw [show f + 54 = (f + 53) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [g25_call_elab aenv _ _ "gLoop4" (by decide) rfl, show f + 53 = (f + 15) + 38 from rfl]
    exact gLoop4_elab_cost eenv lenv (f + 15) _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      (v "w4") (v "W4") (v "f" - 1) (v "trunc") _ tanf tbar hanf hbar (hv "w4" (by decide))
      (hv "W4" (by decide)) hfv (hv "trunc" (by decide)) (ht "offL4" (by decide)) hw4
  rw [show f + 53 = (f + 52) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [g25_call_elab aenv _ _ "gUnloop3" (by decide) rfl, show f + 52 = (f + 1) + 51 from rfl]
    exact gUnloop3_elab_cost_gen eenv lenv (f + 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      (v "w3") (v "W3a") (v "W3b") (v "ell" - 1) pmodv _ _ tanf tbar hanf hbar hw3
      (hv "w3" (by decide)) (hv "W3a" (by decide)) (hv "W3b" (by decide)) hellv hpmod'
      (ht "offL3b" (by decide)) (ht "offL3c" (by decide)) (by omega)
  rw [show f + 52 = (f + 51) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [g25_call_elab aenv _ _ "accYSwapG" (by decide) rfl, show f + 51 = (f + 45) + 6 from rfl]
    exact accYSwapG_elab_cost eenv lenv (f + 45) _ _ _ _ _ MapExpr.idM rfl 1 rfl
  · rw [show f + 51 = (f + 26) + 25 from rfl]
    exact abUnreduce_elab_cost eenv lenv (f + 26) _ _ _ _ _ MapExpr.idM rfl (v "D") (v "cl") pm1v
      (hv "D" (by decide)) (hv "cl" (by decide)) hpm1' hcl

/-! ## The loop over the primes -/

/-- `abPrimes` is `P` primes: prime `k` at its index, with the values `pm1 k` and `pmod k` of
its two moduli. -/
def abPrimesCost (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) : Cost :=
  sumCost (v "P") (fun k => abOnePrimeCost v tanf tbar k (pm1 k) (pmod k))

set_option maxHeartbeats 1000000 in
/-- **The parsed call `abPrimes(cb)` prices to `abPrimesCost`**, at every parameter point. -/
theorem abPrimes_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (v : String → Nat)
    (tanf tbar pm1 pmod : Nat → Nat) (cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hv : Reads eenv aenv v)
    (hPm1 : ∀ k, k < v "P" → (GExpr.idx "Pm1" (GExpr.lit k)).eval eenv aenv = pm1 k)
    (hPmod : ∀ k, k < v "P" → (GExpr.idx "Pmod" (GExpr.lit k)).eval eenv aenv = pmod k)
    (hw1 : 1 ≤ v "w1") (hD : 2 ≤ v "D") (hcl : 2 ≤ v "cl") (hw3 : 1 ≤ v "w3")
    (hell : 1 ≤ v "ell") (hw4 : 2 ≤ v "w4") (hf : 1 ≤ v "f") :
    (elabAt abGadgets aenv (f + 61) eenv (Circ.call "abPrimes" [cbE] mm)).costN? 0 lenv aenv
      = some (abPrimesCost v tanf tbar pm1 pmod) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := abPrimes_defines
  have hsub : d.body.substE (d.params.zip ([cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = abPrimesBody (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact abPrimesBody_substE _
  rw [show f + 61 = (f + 60) + 1 from rfl,
    FormalRV.QParam.elab_call_idM abGadgets aenv (f + 60) eenv hfind [cbE] hm, hsub, abPrimesBody,
    show f + 60 = (f + 59) + 1 from rfl, FormalRV.QParam.elab_forRange, hv "P" (by decide),
    show (GExpr.lit 0).eval eenv aenv = 0 from rfl, Nat.sub_zero]
  refine cost_unrollAsc_sum_bdd lenv aenv 0
    (fun k => abOnePrimeCost v tanf tbar k (pm1 k) (pmod k)) (v "P") (fun k hk => ?_)
  have hidx : ∀ (nm : String),
      (GExpr.idx nm (GExpr.var "i")).eval (("i", 0 + k) :: eenv) aenv
        = (GExpr.idx nm (GExpr.lit k)).eval eenv aenv := by
    intro nm; simp [nexpr_eval]
  exact abOnePrime_elab_cost (("i", 0 + k) :: eenv) lenv f v tanf tbar (.var "i") _ MapExpr.idM rfl
    k (pm1 k) (pmod k) hanf hbar (hv.under "i" _) (by simp [nexpr_eval])
    ((hidx "Pm1").trans (hPm1 k hk)) ((hidx "Pmod").trans (hPmod k hk))
    hw1 hD hcl hw3 hell hw4 hf

/-! ## The approximate modular exponentiation -/

/-- `abApproxModexp` is three statements: the mask's Hadamards, the primes, and Gidney2025's
tail after the primes, whose table offset is `P*primeStride`. -/
def abApproxCost (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) : Cost :=
  scatterBandCost (v "maskBits")
    + (abPrimesCost v tanf tbar pm1 pmod
      + tailCost (v "W1") (v "w1") (v "m") (v "D") (v "P" * v "primeStride") tanf tbar)

set_option maxHeartbeats 1000000 in
/-- **The parsed call `abApproxModexp(cb)` prices to `abApproxCost`**, at every parameter
point. -/
theorem abApproxModexp_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) (cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hv : Reads eenv aenv v)
    (hPm1 : ∀ k, k < v "P" → (GExpr.idx "Pm1" (GExpr.lit k)).eval eenv aenv = pm1 k)
    (hPmod : ∀ k, k < v "P" → (GExpr.idx "Pmod" (GExpr.lit k)).eval eenv aenv = pmod k)
    (hw1 : 2 ≤ v "w1") (hD : 2 ≤ v "D") (hcl : 2 ≤ v "cl") (hw3 : 1 ≤ v "w3")
    (hell : 1 ≤ v "ell") (hw4 : 2 ≤ v "w4") (hf : 1 ≤ v "f") :
    (elabAt abGadgets aenv (f + 64) eenv
        (Circ.call "abApproxModexp" [cbE] mm)).costN? 0 lenv aenv
      = some (abApproxCost v tanf tbar pm1 pmod) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := abApproxModexp_defines
  have hsub : d.body.substE (d.params.zip ([cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = abApproxBody (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact abApproxBody_substE _
  have htv : (GExpr.mul (GExpr.var "P") (GExpr.var "primeStride")).eval eenv aenv
      = v "P" * v "primeStride" := by
    show (GExpr.var "P").eval eenv aenv * (GExpr.var "primeStride").eval eenv aenv = _
    rw [hv "P" (by decide), hv "primeStride" (by decide)]
  rw [show f + 64 = (f + 63) + 1 from rfl,
    FormalRV.QParam.elab_call_idM abGadgets aenv (f + 63) eenv hfind [cbE] hm, hsub, abApproxBody,
    show f + 63 = (f + 62) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [g25_call_elab aenv _ _ "scatterBand" (by decide) rfl, show f + 62 = (f + 59) + 3 from rfl]
    exact scatterBand_elab_cost eenv lenv (f + 59) MapExpr.idM rfl (v "maskBits")
      (hv "maskBits" (by decide))
  rw [show f + 62 = (f + 61) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · exact abPrimes_elab_cost eenv lenv f v tanf tbar pm1 pmod _ MapExpr.idM rfl hanf hbar hv
      hPm1 hPmod (by omega) hD hcl hw3 hell hw4 hf
  · rw [g25_call_elab aenv _ _ "tailAfterPrimes" (by decide) rfl,
      show f + 61 = (f + 35) + 26 from rfl]
    exact tailAfterPrimes_elab_cost eenv lenv (f + 35) _ MapExpr.idM rfl
      (v "W1") (v "w1") (v "m") (v "D") (v "P" * v "primeStride") tanf tbar hanf hbar
      (hv "W1" (by decide)) (hv "w1" (by decide)) (hv "m" (by decide)) (hv "D" (by decide)) htv
      (by omega) (by omega) hD

/-! ## The program -/

/-- `alicebob` is six statements: the exponent's Hadamards, the approximate modular
exponentiation, the release of the accumulator, the phase gradient and the two Fourier
readouts. -/
def abTopCost (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) : Cost :=
  ({ cliff := v "m" } : Cost)
    + (abApproxCost v tanf tbar pm1 pmod
      + (mzDescCost (v "f" + 1)
        + (gradPrepCost (v "gradBits")
          + (qftTotal (v "mx") (v "gradBits" - 2) + qftTotal (v "my") (v "gradBits" - 2)))))

set_option maxHeartbeats 4000000 in
/-- **The parsed program `alicebob` prices to `abTopCost`**, in the program's own gadget table,
at every parameter point. The program is a `⨾` spine and not a call: its statements sit one to
five levels under it, and the floor `f + 66` is the approximate modular exponentiation's, at the
second level. Every bound is a clause of the program's `requires` or follows from them
(`2 ≤ D` from `2 ≤ cl` and `cl ≤ D`). -/
theorem alicebob_elab_cost {aenv : ArrEnv} (env lenv : VarEnv) (f : Nat) (v : String → Nat)
    (tanf tbar pm1 pmod : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hv : Reads env aenv v)
    (hPm1 : ∀ k, k < v "P" → (GExpr.idx "Pm1" (GExpr.lit k)).eval env aenv = pm1 k)
    (hPmod : ∀ k, k < v "P" → (GExpr.idx "Pmod" (GExpr.lit k)).eval env aenv = pmod k)
    (hw1 : 2 ≤ v "w1") (hD : 2 ≤ v "D") (hcl : 2 ≤ v "cl") (hw3 : 1 ≤ v "w3")
    (hell : 1 ≤ v "ell") (hw4 : 2 ≤ v "w4") (hf : 1 ≤ v "f") (hg : 2 ≤ v "gradBits") :
    (elabAt abGadgets aenv (f + 66) env abProgC).costN? 0 lenv aenv
      = some (abTopCost v tanf tbar pm1 pmod) := by
  have hgb : (GExpr.var "gradBits").eval env aenv = v "gradBits" - 2 + 2 := by
    rw [hv "gradBits" (by decide)]; omega
  have hband := ab_g25_elab aenv (f + 65) env
    (Circ.forRange "b" (.lit 0) (.var "m") (Circ.H (GExpr.add (.var "expBase") (.var "b"))))
    (by decide)
  rw [abProgC_eq]
  unfold FormalRV.Audit.Gidney2025.TopFramed.progWith gProgC
  rw [show f + 66 = (f + 65) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [hband, show f + 65 = (f + 63) + 2 from rfl]
    exact cost_H_band lenv env (f + 63) (v "m") (hv "m" (by decide))
  rw [show f + 65 = (f + 64) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · exact abApproxModexp_elab_cost env lenv f v tanf tbar pm1 pmod _ MapExpr.idM rfl hanf hbar hv
      hPm1 hPmod hw1 hD hcl hw3 hell hw4 hf
  rw [show f + 64 = (f + 63) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [g25_call_elab aenv _ _ "mzDescending" (by decide) rfl,
      show f + 63 = (f + 57) + 6 from rfl]
    exact mzDescending_elab_cost env lenv (f + 57) _ _ _ _ MapExpr.idM rfl (v "f" + 1)
      (by show (GExpr.var "f").eval env aenv + 1 = v "f" + 1; rw [hv "f" (by decide)])
  rw [show f + 63 = (f + 62) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [g25_call_elab aenv _ _ "gGradientPrep" (by decide) rfl,
      show f + 62 = (f + 58) + 4 from rfl]
    exact gGradientPrep_elab_cost env lenv (f + 58) _ _ MapExpr.idM rfl (v "gradBits")
      (hv "gradBits" (by decide))
  rw [show f + 62 = (f + 61) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [g25_call_elab aenv _ _ "gQftMeasure" (by decide) rfl,
      show f + 61 = (f + 37) + 24 from rfl]
    exact gQftMeasure_elab_cost env lenv (f + 37) _ _ _ _ _ MapExpr.idM rfl (v "mx")
      (v "gradBits" - 2) (hv "mx" (by decide)) hgb
  · rw [g25_call_elab aenv _ _ "gQftMeasure" (by decide) rfl,
      show f + 61 = (f + 37) + 24 from rfl]
    exact gQftMeasure_elab_cost env lenv (f + 37) _ _ _ _ _ MapExpr.idM rfl (v "my")
      (v "gradBits" - 2) (hv "my" (by decide)) hgb

/-! ## The rows' `define`s, over `ℕ`

The Toffoli `define`s of `Gidney2025.prog` and of `AliceBob.prog` that the rows of this program
read, as functions of the parameter values. `toffVent(n)` and `toffTail` are Gidney2025's
`toffVentN` and `tailToffN`. -/

/-- `toffLk(a) = 2^a - a - 1` -/
def toffLkN (a : Nat) : Nat := 2 ^ a - a - 1

/-- `toffL1(WW, wW, DW) = WW*(toffLk(wW) + DW - 1)` -/
def toffL1N (W w D : Nat) : Nat := W * (toffLkN w + D - 1)

/-- `toffL3(wW, WA, WB, ellW) = toffLk(2*wW) + (WA - 2)*WB*toffL3Step(wW, ellW)`, with
`toffL3Step(wW, ellW) = toffLk(2*wW) + 2*ellW` -/
def toffL3N (w WA WB ell : Nat) : Nat :=
  toffLkN (2 * w) + (WA - 2) * WB * (toffLkN (2 * w) + 2 * ell)

/-- `toffL4(wW, WF, fW) = WF*toffL4Step(wW, fW)`, with
`toffL4Step(wW, fW) = 2*toffLk(wW) + 3*fW + 1 + toffVent(wW)` -/
def toffL4N (w WF f : Nat) : Nat := WF * (2 * toffLkN w + 3 * f + 1 + toffVentN w)

/-- `toffU3(wW, WA, WB, ellW) = (WA - 2)*2*WB*toffU3Step(wW, ellW) + toffVent(2*wW)`, with
`toffU3Step(wW, ellW) = 2*toffLk(2*wW) + 3*ellW + 1 + toffVent(2*wW)` -/
def toffU3N (w WA WB ell : Nat) : Nat :=
  (WA - 2) * 2 * WB * (2 * toffLkN (2 * w) + 3 * ell + 1 + toffVentN (2 * w)) + toffVentN (2 * w)

/-- `toffQft(w, g) = (w - 1)*(g - 1)` -/
def toffQftN (w g : Nat) : Nat := (w - 1) * (g - 1)

/-- `abToffReduce(DW, clW) = (DW - clW)*(2*clW - 1)` -/
def abToffReduceN (D cl : Nat) : Nat := (D - cl) * (2 * cl - 1)

/-- `abToffOnePrime() = toffL1(W1, w1, D) + 2*abToffReduce(D, cl) + toffL3(w3, W3a, W3b, ell)
+ toffL4(w4, W4, f) + toffU3(w3, W3a, W3b, ell)` -/
def abToffOnePrimeN (v : String → Nat) : Nat :=
  toffL1N (v "W1") (v "w1") (v "D") + 2 * abToffReduceN (v "D") (v "cl")
    + toffL3N (v "w3") (v "W3a") (v "W3b") (v "ell") + toffL4N (v "w4") (v "W4") (v "f")
    + toffU3N (v "w3") (v "W3a") (v "W3b") (v "ell")

/-- `abToffApprox(P) = P*abToffOnePrime() + toffTail(P*primeStride)`, with
`toffTail(tOff) = toffL1(W1, w1, D) + W1*toffVent(w1)` -/
def abToffApproxN (v : String → Nat) : Nat :=
  v "P" * abToffOnePrimeN v + tailToffN (v "W1") (v "w1") (v "D")

/-- the `toffoli` entry of the row of `alicebob`:
`abToffApprox(P) + toffQft(mx, gradBits) + toffQft(my, gradBits)` -/
def abToffTopN (v : String → Nat) : Nat :=
  abToffApproxN v + toffQftN (v "mx") (v "gradBits") + toffQftN (v "my") (v "gradBits")

/-- `toffVent(2*w) = 2*toffLk(w)`: both halves of an even width are `w`. -/
theorem toffVentN_two_mul (w : Nat) : toffVentN (2 * w) = 2 * toffLkN w := by
  unfold toffVentN toffLkN
  rw [Nat.mul_div_cancel_left w (by norm_num : 0 < 2), show 2 * w - w = w by omega]
  ring

/-! ## The fields of the two reductions -/

/-- The Toffoli field of `abReduce` is `abToffReduce(D, cl)`: `2*cl - 1` a trip. -/
theorem abReduceCost_toff (D cl md : Nat) (hcl : 2 ≤ cl) :
    (abReduceCost D cl md).toff = abToffReduceN D cl := by
  show (D - cl) * (2 * (cl - 2) + 3) = (D - cl) * (2 * cl - 1)
  congr 1
  omega

/-- The Toffoli field of `abUnreduce` is `abToffReduce(D, cl)`. -/
theorem abUnreduceCost_toff (D cl md : Nat) (hcl : 2 ≤ cl) :
    (abUnreduceCost D cl md).toff = abToffReduceN D cl := by
  show (D - cl) * (2 * (cl - 2) + 3) = (D - cl) * (2 * cl - 1)
  congr 1
  omega

theorem abReduceCost_t (D cl md : Nat) :
    (abReduceCost D cl md).t = 7 * (abReduceCost D cl md).toff := by
  show (D - cl) * (14 * (cl - 2) + 21) = 7 * ((D - cl) * (2 * (cl - 2) + 3))
  ring

theorem abUnreduceCost_t (D cl md : Nat) :
    (abUnreduceCost D cl md).t = 7 * (abUnreduceCost D cl md).toff := by
  show (D - cl) * (14 * (cl - 2) + 21) = 7 * ((D - cl) * (2 * (cl - 2) + 3))
  ring

theorem abReduceCost_rot (D cl md : Nat) : (abReduceCost D cl md).rot = 0 :=
  Nat.mul_zero _

theorem abUnreduceCost_rot (D cl md : Nat) : (abUnreduceCost D cl md).rot = 0 :=
  Nat.mul_zero _

/-- The measurement field of `abReduce` is its Toffoli field, as the row states. -/
theorem abReduceCost_meas (D cl md : Nat) :
    (abReduceCost D cl md).meas = (abReduceCost D cl md).toff := rfl

/-- The measurement field of `abUnreduce` is its Toffoli field, as the row states. -/
theorem abUnreduceCost_meas (D cl md : Nat) :
    (abUnreduceCost D cl md).meas = (abUnreduceCost D cl md).toff := rfl

/-! ## The fields of one prime, of the primes and of the approximate modular exponentiation -/

/-- **The Toffoli field of `abOnePrime` is `abToffOnePrime()`**: it reads neither the prime's
index nor its moduli nor a table. -/
theorem abOnePrimeCost_toff (v : String → Nat) (tanf tbar : Nat → Nat) (iv pm1v pmodv : Nat)
    (hD : 1 ≤ v "D") (hcl : 2 ≤ v "cl") (hell : 1 ≤ v "ell") (hf : 1 ≤ v "f") :
    (abOnePrimeCost v tanf tbar iv pm1v pmodv).toff = abToffOnePrimeN v := by
  have e1 : v "ell" - 1 + 1 = v "ell" := by omega
  have e2 : v "f" - 1 + 1 = v "f" := by omega
  simp only [abOnePrimeCost, cost_add_eq]
  rw [l1Total_toff_eq _ _ _ _ _ _ hD, abReduceCost_toff _ _ _ hcl, l3Total_toff, l4Total_toff_eq,
    u3Total_toff_eq, abUnreduceCost_toff _ _ _ hcl, e1, e2]
  simp only [abToffOnePrimeN, toffL1N, toffL3N, toffL4N, toffU3N, toffVentN_two_mul, toffLkN]
  omega

theorem abOnePrimeCost_t (v : String → Nat) (tanf tbar : Nat → Nat) (iv pm1v pmodv : Nat) :
    (abOnePrimeCost v tanf tbar iv pm1v pmodv).t
      = 7 * (abOnePrimeCost v tanf tbar iv pm1v pmodv).toff := by
  simp only [abOnePrimeCost, cost_add_eq]
  rw [l1Total_t_eq, abReduceCost_t, l3Total_t, l4Total_t_eq, u3Total_t_eq, abUnreduceCost_t]
  ring

theorem abOnePrimeCost_rot (v : String → Nat) (tanf tbar : Nat → Nat) (iv pm1v pmodv : Nat) :
    (abOnePrimeCost v tanf tbar iv pm1v pmodv).rot = 0 := by
  simp only [abOnePrimeCost, cost_add_eq]
  rw [l1Total_rot_eq, abReduceCost_rot, l3Total_rot, l4Total_rot_eq, u3Total_rot_eq,
    abUnreduceCost_rot]

/-- **The Toffoli field of `abPrimes` is `P*abToffOnePrime()`.** -/
theorem abPrimesCost_toff (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat)
    (hD : 1 ≤ v "D") (hcl : 2 ≤ v "cl") (hell : 1 ≤ v "ell") (hf : 1 ≤ v "f") :
    (abPrimesCost v tanf tbar pm1 pmod).toff = v "P" * abToffOnePrimeN v := by
  show ∑ k ∈ Finset.range (v "P"), (abOnePrimeCost v tanf tbar k (pm1 k) (pmod k)).toff = _
  rw [Finset.sum_congr rfl (fun k _ => abOnePrimeCost_toff v tanf tbar k (pm1 k) (pmod k)
    hD hcl hell hf)]
  simp [Finset.sum_const, Finset.card_range]

theorem abPrimesCost_t (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) :
    (abPrimesCost v tanf tbar pm1 pmod).t = 7 * (abPrimesCost v tanf tbar pm1 pmod).toff := by
  show ∑ k ∈ Finset.range (v "P"), (abOnePrimeCost v tanf tbar k (pm1 k) (pmod k)).t
    = 7 * ∑ k ∈ Finset.range (v "P"), (abOnePrimeCost v tanf tbar k (pm1 k) (pmod k)).toff
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => abOnePrimeCost_t v tanf tbar k (pm1 k) (pmod k))

theorem abPrimesCost_rot (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) :
    (abPrimesCost v tanf tbar pm1 pmod).rot = 0 := by
  show ∑ k ∈ Finset.range (v "P"), (abOnePrimeCost v tanf tbar k (pm1 k) (pmod k)).rot = 0
  rw [Finset.sum_congr rfl (fun k _ => abOnePrimeCost_rot v tanf tbar k (pm1 k) (pmod k))]
  simp

/-- **The Toffoli field of `abApproxModexp` is `abToffApprox(P)`**: the primes and the tail;
the mask is Hadamards. -/
theorem abApproxCost_toff (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat)
    (hD : 1 ≤ v "D") (hcl : 2 ≤ v "cl") (hell : 1 ≤ v "ell") (hf : 1 ≤ v "f") :
    (abApproxCost v tanf tbar pm1 pmod).toff = abToffApproxN v := by
  simp only [abApproxCost, scatterBandCost, tailCost, cost_add_eq]
  rw [abPrimesCost_toff v tanf tbar pm1 pmod hD hcl hell hf, abToffApproxN]
  omega

theorem abApproxCost_t (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) :
    (abApproxCost v tanf tbar pm1 pmod).t = 7 * (abApproxCost v tanf tbar pm1 pmod).toff := by
  simp only [abApproxCost, scatterBandCost, tailCost, cost_add_eq]
  rw [abPrimesCost_t]
  ring

theorem abApproxCost_rot (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) :
    (abApproxCost v tanf tbar pm1 pmod).rot = 0 := by
  simp only [abApproxCost, scatterBandCost, tailCost, cost_add_eq]
  rw [abPrimesCost_rot]

/-! ## The fields of the program -/

/-- **The Toffoli field of the program is its row's**:
`abToffApprox(P) + toffQft(mx, gradBits) + toffQft(my, gradBits)`. -/
theorem abTopCost_toff (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat)
    (hD : 1 ≤ v "D") (hcl : 2 ≤ v "cl") (hell : 1 ≤ v "ell") (hf : 1 ≤ v "f")
    (hg : 2 ≤ v "gradBits") :
    (abTopCost v tanf tbar pm1 pmod).toff = abToffTopN v := by
  have eg : v "gradBits" - 2 + 1 = v "gradBits" - 1 := by omega
  simp only [abTopCost, cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [abApproxCost_toff v tanf tbar pm1 pmod hD hcl hell hf, qft_toff_sum, qft_toff_sum, eg,
    abToffTopN, toffQftN, toffQftN]
  omega

/-- **The `t` field of the program is its row's**: seven a Toffoli gate, and one for the phase
gradient when `3 ≤ gradBits`. -/
theorem abTopCost_t (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) :
    (abTopCost v tanf tbar pm1 pmod).t
      = 7 * (abTopCost v tanf tbar pm1 pmod).toff + (if 3 ≤ v "gradBits" then 1 else 0) := by
  simp only [abTopCost, cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [abApproxCost_t, qft_t_sum, qft_t_sum, qft_toff_sum, qft_toff_sum]
  split <;> omega

/-- **The `rot` field of the program is its row's**: `max(0, gradBits - 3)`, the rotations of
the phase gradient finer than a T gate. -/
theorem abTopCost_rot (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) :
    (abTopCost v tanf tbar pm1 pmod).rot = v "gradBits" - 3 := by
  simp only [abTopCost, cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [abApproxCost_rot, qft_rot_sum, qft_rot_sum]
  omega

/-! ## The paper's point -/

/-- The paper's RSA-2048 point (Table `tab:algo_parameter_value` and the widths of
`Semantic/Validation/PointTables.params`): 22,658 primes of 20 bits, a discrete-logarithm
register of 31 qubits in 214 windows of 6, 7 windows of 3 for the residue, 4 windows of 5 and an
accumulator of 33 qubits, an exponent of 1152 + 128 qubits and a phase gradient of 25. -/
def PaperPoint (v : String → Nat) : Prop :=
  v "P" = 22658 ∧ v "W1" = 214 ∧ v "w1" = 6 ∧ v "D" = 31 ∧ v "cl" = 20 ∧ v "w3" = 3
    ∧ v "W3a" = 7 ∧ v "W3b" = 7 ∧ v "ell" = 20 ∧ v "w4" = 5 ∧ v "W4" = 4 ∧ v "f" = 33
    ∧ v "mx" = 1152 ∧ v "my" = 128 ∧ v "gradBits" = 25

open FormalRV.Audit.AliceBob.Semantic.Validation in
/-- The values of the point of `Semantic/Validation` are the paper's point. -/
theorem uS_paperPoint : PaperPoint uS :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The rows' Toffoli `define`s at the paper's point**: a reduction 429, a prime 36,374, the
oracle `abToffApprox(P)` 824,182,422, the two Fourier readouts 30,672 and the program
824,213,094. -/
theorem toffoli_at_point (v : String → Nat) (hv : PaperPoint v) :
    abToffReduceN (v "D") (v "cl") = 429 ∧ abToffOnePrimeN v = 36374
      ∧ abToffApproxN v = 824182422
      ∧ toffQftN (v "mx") (v "gradBits") + toffQftN (v "my") (v "gradBits") = 30672
      ∧ abToffTopN v = 824213094 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hv
  simp only [abToffTopN, abToffApproxN, abToffOnePrimeN, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15]
  decide

/-- **At the paper's point the parsed program has 824,213,094 Toffoli gates**: in any
environment whose names read the point's values, the elaborated program prices, its Toffoli
field is that number, its `t` field seven times it and one, and its `rot` field 22. -/
theorem alicebob_toffoli_at_point {aenv : ArrEnv} (env lenv : VarEnv) (f : Nat)
    (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hv : Reads env aenv v)
    (hPm1 : ∀ k, k < v "P" → (GExpr.idx "Pm1" (GExpr.lit k)).eval env aenv = pm1 k)
    (hPmod : ∀ k, k < v "P" → (GExpr.idx "Pmod" (GExpr.lit k)).eval env aenv = pmod k)
    (hp : PaperPoint v) :
    ∃ c : Cost, (elabAt abGadgets aenv (f + 66) env abProgC).costN? 0 lenv aenv = some c
      ∧ c.toff = 824213094 ∧ c.t = 7 * 824213094 + 1 ∧ c.rot = 22 := by
  have hn := toffoli_at_point v hp
  obtain ⟨-, -, h3, h4, h5, h6, -, -, h9, h10, -, h12, -, -, h15⟩ := hp
  have htoff : (abTopCost v tanf tbar pm1 pmod).toff = 824213094 :=
    (abTopCost_toff v tanf tbar pm1 pmod (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans hn.2.2.2.2
  refine ⟨abTopCost v tanf tbar pm1 pmod,
    alicebob_elab_cost env lenv f v tanf tbar pm1 pmod hanf hbar hv hPm1 hPmod (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), htoff, ?_, ?_⟩
  · rw [abTopCost_t, htoff, h15]; rfl
  · rw [abTopCost_rot, h15]

open FormalRV.Audit.AliceBob.Semantic.Validation in
/-- **The parsed program at the point of `Semantic/Validation`**, its environment `params` and
its arrays `aenvS` (the constructed lookup tables and the 22,658 primes of the residue system),
has 824,213,094 Toffoli gates. -/
theorem alicebob_toffoli_at_paper_point (f : Nat) (lenv : VarEnv) :
    ∃ c : Cost, (elabAt abGadgets aenvS (f + 66) params abProgC).costN? 0 lenv aenvS = some c
      ∧ c.toff = 824213094 ∧ c.t = 7 * 824213094 + 1 ∧ c.rot = 22 :=
  alicebob_toffoli_at_point params lenv f uS tanfR tbarR (fun k => prR k - 1) prR rfl rfl
    (fun s _ => params_values s) (fun _ _ => rfl) (fun _ _ => rfl) uS_paperPoint

/-- **At the paper's point the oracle has 824,182,422 Toffoli gates**: the parsed call
`abApproxModexp(cb)` prices and its Toffoli field is that number. -/
theorem oracle_toffoli_at_point {aenv : ArrEnv} (env lenv : VarEnv) (f : Nat)
    (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) (cbE : GExpr)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hv : Reads env aenv v)
    (hPm1 : ∀ k, k < v "P" → (GExpr.idx "Pm1" (GExpr.lit k)).eval env aenv = pm1 k)
    (hPmod : ∀ k, k < v "P" → (GExpr.idx "Pmod" (GExpr.lit k)).eval env aenv = pmod k)
    (hp : PaperPoint v) :
    ∃ c : Cost, (elabAt abGadgets aenv (f + 64) env
        (Circ.call "abApproxModexp" [cbE] MapExpr.idM)).costN? 0 lenv aenv = some c
      ∧ c.toff = 824182422 := by
  have hn := toffoli_at_point v hp
  obtain ⟨-, -, h3, h4, h5, h6, -, -, h9, h10, -, h12, -, -, -⟩ := hp
  exact ⟨abApproxCost v tanf tbar pm1 pmod,
    abApproxModexp_elab_cost env lenv f v tanf tbar pm1 pmod cbE MapExpr.idM rfl hanf hbar hv hPm1
      hPmod (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    (abApproxCost_toff v tanf tbar pm1 pmod (by omega) (by omega) (by omega) (by omega)).trans
      hn.2.2.1⟩

/-! ## The oracle against the paper's rows -/

/-- The steps of one prime in which a cell of `Gidney2025.prog` is one qubit wider than the
paper's row, weighted by the Toffoli gates that adds: one in each of the `(c - 2)*c` steps of
ComputeResidue, two in each of the `2*(c - 2)*c` steps of its adjoint and two in each of the
`⌈ell / w4⌉` steps of AccumulateResidue, `c = ⌈ell / w3⌉`. -/
def widerPerPrime (i : PaperModel.Instance) : ℕ :=
  let c := (i.ell + i.w3 - 1) / i.w3
  (c - 2) * c + 2 * (2 * ((c - 2) * c)) + 2 * ((i.ell + i.w4 - 1) / i.w4)

open FormalRV.Audit.AliceBob.PaperModel in
/-- **The oracle's count against the paper's.** At the paper's point the oracle `abToffApprox(P)`
has 824,182,422 Toffoli gates: the paper's rows with every phase correction applied, 820,036,008,
and `widerPerPrime = 35 + 140 + 8 = 183` a prime. The paper's own count, 756,299,054, is the
expectation of those rows, each correction at one half. -/
theorem oracle_against_paper (v : String → Nat) (hv : PaperPoint v) :
    abToffApproxN v = 824182422
      ∧ abToffApproxN v = toffoliEveryCorrection rsa2048 + widerPerPrime rsa2048 * rsa2048.primes
      ∧ toffoliEveryCorrection rsa2048 = 820036008
      ∧ widerPerPrime rsa2048 = 183
      ∧ (824182422 : ℕ) = 820036008 + 183 * 22658
      ∧ toffoliPerShot rsa2048 = 756299054 := by
  have h := (toffoli_at_point v hv).2.2.1
  refine ⟨h, ?_, toffoli_every_correction.1, by decide, by norm_num, toffoli_per_shot⟩
  rw [h, toffoli_every_correction.1]
  decide

#verify_clean abReduce_defines
#verify_clean abUnreduce_defines
#verify_clean abReduce_elab_cost
#verify_clean abUnreduce_elab_cost
#verify_clean abOnePrime_elab_cost
#verify_clean abPrimes_elab_cost
#verify_clean abApproxModexp_elab_cost
#verify_clean alicebob_elab_cost
#verify_clean abReduceCost_toff
#verify_clean abUnreduceCost_toff
#verify_clean abOnePrimeCost_toff
#verify_clean abPrimesCost_toff
#verify_clean abApproxCost_toff
#verify_clean abTopCost_toff
#verify_clean abTopCost_t
#verify_clean abTopCost_rot
#verify_clean uS_paperPoint
#verify_clean toffoli_at_point
#verify_clean alicebob_toffoli_at_point
#verify_clean alicebob_toffoli_at_paper_point
#verify_clean oracle_toffoli_at_point
#verify_clean oracle_against_paper

end FormalRV.Audit.AliceBob.ResourceCount
