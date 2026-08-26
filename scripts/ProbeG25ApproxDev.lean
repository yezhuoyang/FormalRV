/-
  scripts/ProbeG25ApproxDev.lean — SCRATCH DEV MODULE for §32 (`gApproxModexp`).
  ⚠ NOT A DELIVERABLE.  Everything here moves into
  `FormalRV/Audit/Gidney2025/ResourceProof.lean` once it builds.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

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

/-! ### §32a THE PARSE — `gPrimes` and `gApproxModexp`, off the `repr` dump

⚠ `gPrimes` HAS NO `spec` BLOCK.  It is one of the 53 gadgets and NOT one of the 25 `resource`
blocks; it exists because `firstOriginsX` refuses a `for` loop as a `surelyOrigin`, so the loop had
to become a unit of its own.  It therefore gets a pricing lemma and no column. -/

def primesBody (cb : GExpr) : Circ :=
  Circ.forRange
    "i"
    (GExpr.lit 0)
    (GExpr.var "P")
    (Circ.call
      "gOnePrime"
      [GExpr.var "i",
       GExpr.add
         (cb)
         (GExpr.mul
           (GExpr.var "i")
           (GExpr.add
             (GExpr.add
               (GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.mul
                       (GExpr.var "W1")
                       (GExpr.sub
                         (GExpr.add
                           (GExpr.sub
                             (GExpr.pow
                               (GExpr.lit 2)
                               (GExpr.var "w1"))
                             (GExpr.var "w1"))
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.var "D")))
                         (GExpr.lit 2)))
                     (GExpr.mul
                       (GExpr.sub
                         (GExpr.var "D")
                         (GExpr.var "cl"))
                       (GExpr.sub
                         (GExpr.add
                           (GExpr.var "D")
                           (GExpr.var "cl"))
                         (GExpr.lit 2))))
                   (GExpr.add
                     (GExpr.add
                       (GExpr.add
                         (GExpr.sub
                           (GExpr.sub
                             (GExpr.pow
                               (GExpr.lit 2)
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.var "w3")))
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.var "w3")))
                           (GExpr.lit 1))
                         (GExpr.mul
                           (GExpr.sub
                             (GExpr.var "W3a")
                             (GExpr.lit 2))
                           (GExpr.add
                             (GExpr.add
                               (GExpr.mul
                                 (GExpr.var "W3b")
                                 (GExpr.add
                                   (GExpr.sub
                                     (GExpr.pow
                                       (GExpr.lit 2)
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.mul
                                       (GExpr.lit 2)
                                       (GExpr.var "w3")))
                                   (GExpr.mul
                                     (GExpr.lit 3)
                                     (GExpr.var "ell"))))
                               (GExpr.var "ell"))
                             (GExpr.lit 1))))
                       (GExpr.var "ell"))
                     (GExpr.lit 1)))
                 (GExpr.mul
                   (GExpr.var "W4")
                   (GExpr.sub
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.sub
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.var "w4"))
                               (GExpr.var "w4")))
                           (GExpr.mul
                             (GExpr.lit 5)
                             (GExpr.var "f")))
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.div
                             (GExpr.var "w4")
                             (GExpr.lit 2))))
                       (GExpr.pow
                         (GExpr.lit 2)
                         (GExpr.sub
                           (GExpr.var "w4")
                           (GExpr.div
                             (GExpr.var "w4")
                             (GExpr.lit 2)))))
                     (GExpr.var "w4"))))
               (GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.mul
                       (GExpr.sub
                         (GExpr.var "W3a")
                         (GExpr.lit 2))
                       (GExpr.mul
                         (GExpr.mul
                           (GExpr.lit 2)
                           (GExpr.var "W3b"))
                         (GExpr.add
                           (GExpr.add
                             (GExpr.add
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.sub
                                   (GExpr.sub
                                     (GExpr.pow
                                       (GExpr.lit 2)
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.mul
                                       (GExpr.lit 2)
                                       (GExpr.var "w3")))
                                   (GExpr.lit 1)))
                               (GExpr.mul
                                 (GExpr.lit 5)
                                 (GExpr.var "ell")))
                             (GExpr.lit 5))
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.sub
                               (GExpr.sub
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.var "w3"))
                                 (GExpr.var "w3"))
                               (GExpr.lit 1))))))
                     (GExpr.mul
                       (GExpr.lit 2)
                       (GExpr.var "ell")))
                   (GExpr.lit 2))
                 (GExpr.mul
                   (GExpr.lit 2)
                   (GExpr.sub
                     (GExpr.sub
                       (GExpr.pow
                         (GExpr.lit 2)
                         (GExpr.var "w3"))
                       (GExpr.var "w3"))
                     (GExpr.lit 1)))))
             (GExpr.mul
               (GExpr.sub
                 (GExpr.var "D")
                 (GExpr.var "cl"))
               (GExpr.sub
                 (GExpr.add
                   (GExpr.var "D")
                   (GExpr.var "cl"))
                 (GExpr.lit 2)))))]
      (MapExpr.idM))

theorem gPrimes_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gPrimes" = some d
      ∧ d.params = ["cb"] ∧ d.body = primesBody (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

theorem primesBody_substE (x : GExpr) :
    (primesBody (.var "cb")).substE [("cb", x)] = primesBody x := rfl

def approxBody (cb : GExpr) : Circ :=
  Circ.seq
    (Circ.call
      "scatterBand"
      []
      (MapExpr.idM))
    (Circ.seq
      (Circ.call
        "gPrimes"
        [cb]
        (MapExpr.idM))
      (Circ.call
        "tailAfterPrimes"
        [GExpr.add
           (cb)
           (GExpr.mul
             (GExpr.var "P")
             (GExpr.add
               (GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (GExpr.mul
                         (GExpr.var "W1")
                         (GExpr.sub
                           (GExpr.add
                             (GExpr.sub
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.var "w1"))
                               (GExpr.var "w1"))
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.var "D")))
                           (GExpr.lit 2)))
                       (GExpr.mul
                         (GExpr.sub
                           (GExpr.var "D")
                           (GExpr.var "cl"))
                         (GExpr.sub
                           (GExpr.add
                             (GExpr.var "D")
                             (GExpr.var "cl"))
                           (GExpr.lit 2))))
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.sub
                             (GExpr.sub
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.var "w3")))
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.var "w3")))
                             (GExpr.lit 1))
                           (GExpr.mul
                             (GExpr.sub
                               (GExpr.var "W3a")
                               (GExpr.lit 2))
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.mul
                                   (GExpr.var "W3b")
                                   (GExpr.add
                                     (GExpr.sub
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.var "w3")))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.mul
                                       (GExpr.lit 3)
                                       (GExpr.var "ell"))))
                                 (GExpr.var "ell"))
                               (GExpr.lit 1))))
                         (GExpr.var "ell"))
                       (GExpr.lit 1)))
                   (GExpr.mul
                     (GExpr.var "W4")
                     (GExpr.sub
                       (GExpr.add
                         (GExpr.add
                           (GExpr.add
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.sub
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.var "w4"))
                                 (GExpr.var "w4")))
                             (GExpr.mul
                               (GExpr.lit 5)
                               (GExpr.var "f")))
                           (GExpr.pow
                             (GExpr.lit 2)
                             (GExpr.div
                               (GExpr.var "w4")
                               (GExpr.lit 2))))
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.sub
                             (GExpr.var "w4")
                             (GExpr.div
                               (GExpr.var "w4")
                               (GExpr.lit 2)))))
                       (GExpr.var "w4"))))
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (GExpr.mul
                         (GExpr.sub
                           (GExpr.var "W3a")
                           (GExpr.lit 2))
                         (GExpr.mul
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.var "W3b"))
                           (GExpr.add
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.sub
                                     (GExpr.sub
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.var "w3")))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.lit 1)))
                                 (GExpr.mul
                                   (GExpr.lit 5)
                                   (GExpr.var "ell")))
                               (GExpr.lit 5))
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.sub
                                 (GExpr.sub
                                   (GExpr.pow
                                     (GExpr.lit 2)
                                     (GExpr.var "w3"))
                                   (GExpr.var "w3"))
                                 (GExpr.lit 1))))))
                       (GExpr.mul
                         (GExpr.lit 2)
                         (GExpr.var "ell")))
                     (GExpr.lit 2))
                   (GExpr.mul
                     (GExpr.lit 2)
                     (GExpr.sub
                       (GExpr.sub
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.var "w3"))
                         (GExpr.var "w3"))
                       (GExpr.lit 1)))))
               (GExpr.mul
                 (GExpr.sub
                   (GExpr.var "D")
                   (GExpr.var "cl"))
                 (GExpr.sub
                   (GExpr.add
                     (GExpr.var "D")
                     (GExpr.var "cl"))
                   (GExpr.lit 2)))))]
        (MapExpr.idM)))

theorem gApproxModexp_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gApproxModexp" = some d
      ∧ d.params = ["cb"] ∧ d.body = approxBody (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

theorem approxBody_substE (x : GExpr) :
    (approxBody (.var "cb")).substE [("cb", x)] = approxBody x := rfl

/-! ### §32b THE LEDGER

★ `pAt` IS BOUNDED, AND THAT IS WHAT MAKES THE PER-PRIME PRECONDITIONS UNIFORM.  `pAt(i)` is one
of six literals, the largest `65171`, so `pAt(i) - 1 < 2^cl` for EVERY `i` as soon as
`65171 ≤ 2^cl` — one scalar conjunct in place of a `∀ i < P`. -/

theorem pAtN_le (i : Nat) : pAtN i ≤ 65171 := by
  simp only [pAtN]; split_ifs <;> norm_num

/-- ★ the `i`-th prime's ledger: `gOnePrime`'s six-callee cost with the TWO array reads discharged
    against `pAt` and the FOUR cube offsets at `i·primeStride + off…`. -/
def onePrimeAt (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) (i : Nat) : Cost :=
  onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    (pAtN i - 1) (pAtN i) (i * psv + o1v) (i * psv + o3cv) (i * psv + o3bv)
    (i * psv + o4v) tanf tbar

/-- ★ `gPrimes` IS `P` PRIMES AND NOTHING ELSE — the field-wise `Σ` that
    `cost_call_forRange_sum_bdd` produces, written out so the pricing lemma's conclusion is
    `rfl`-shaped. -/
def primesCost (Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := ∑ k ∈ Finset.range Pv,
      (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3bv o3cv o4v tanf tbar k).t
  , toff  := ∑ k ∈ Finset.range Pv,
      (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3bv o3cv o4v tanf tbar k).toff
  , cliff := ∑ k ∈ Finset.range Pv,
      (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3bv o3cv o4v tanf tbar k).cliff
  , rot   := ∑ k ∈ Finset.range Pv,
      (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3bv o3cv o4v tanf tbar k).rot
  , meas  := ∑ k ∈ Finset.range Pv,
      (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3bv o3cv o4v tanf tbar k).meas }

/-- ★ `gApproxModexp` IS THREE STATEMENTS: the mask cascade, the `P` primes, and the tail — in
    exactly the nesting `Grover.cost_seq` produces off the right-nested `⨾` spine. -/
def approxCost (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) : Cost :=
  scatterBandCost mbv
    + (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3bv o3cv o4v tanf tbar
      + tailCost W1v w1v mv Dv (Pv * psv) tanf tbar)

/-! ### §32c THE CIRCUIT HALF

⚠⚠ **THE FUEL FLOORS, COMPUTED FROM THE PARSE.**  `gPrimes` is one `for` over one `.call`, and
`cost_call_forRange_sum_bdd` concludes at `F + 2` with the cell at `F` — the call peel and the
`forRange` peel, one level each — so with `gOnePrime` demanding `+53` the `gPrimes` column sits at
**`f + 55`**.  `gApproxModexp` is a right-nested three-statement `⨾` spine: the call peel puts the
body at `F₀−1`, `scatterBand` sits at `F₀−2` and BOTH `gPrimes` and `tailAfterPrimes` at `F₀−3`.
The three demands are `3`, `55`, `25`, so the three floors are `5`, **`58`**, `28`, and `F₀ = 58`
is `gPrimes`'s. -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gPrimes`'s PRICE** — `P` trips, each a whole `gOnePrime`, at ABSTRACT widths.

⚠⚠ **`hPm1` AND `hPmod` ARE NOT IN `spec gApproxModexp`'s `requires`, AND THAT IS A FINDING, NOT A
CONVENIENCE.**  `spec gOnePrime` carries `Pmod[i] = pAt(i)` and `Pm1[i] = pAt(i) - 1`; the block
that CALLS it, `P` times, carries neither — nor `2 ≤ cl`, `cl ≤ D`, `2 ≤ W3a`, `0 < W3b`,
`0 < w3` or `2 ≤ w4`.  Nine preconditions the callee demands and the caller does not state.  They
are hypotheses here, named and satisfiable, and §32f reports the gap against the artifact. -/
theorem gPrimes_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v : Nat)
    (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hP : (GExpr.var "P").eval eenv aenv = Pv)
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
    (hps : (GExpr.var "primeStride").eval eenv aenv = psv)
    (ho1 : (GExpr.var "offL1").eval eenv aenv = o1v)
    (ho3b : (GExpr.var "offL3b").eval eenv aenv = o3bv)
    (ho3c : (GExpr.var "offL3c").eval eenv aenv = o3cv)
    (ho4 : (GExpr.var "offL4").eval eenv aenv = o4v)
    (hPm1 : ∀ k, k < Pv → (GExpr.idx "Pm1" (GExpr.lit k)).eval eenv aenv = pAtN k - 1)
    (hPmod : ∀ k, k < Pv → (GExpr.idx "Pmod" (GExpr.lit k)).eval eenv aenv = pAtN k)
    (hw1p : 1 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v) :
    (elabAt gGadgets aenv (f + 55) eenv (Circ.call "gPrimes" [cbE] mm)).costN? 0 lenv aenv
      = some (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                psv o1v o3bv o3cv o4v tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPrimes_defines
  have hsub : d.body.substE (d.params.zip ([cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = primesBody (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact primesBody_substE _
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 53) hfind [cbE] hm rfl hsub
    (fun k => onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                psv o1v o3bv o3cv o4v tanf tbar k)
    Pv (by simpa [GExpr.eval] using hP) ?_) rfl
  intro k hk
  have hiv : (GExpr.var "i").eval (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = k := by
    simp [GExpr.eval]
  have hcons : ∀ (s : String), ("i" == s) = false →
      (GExpr.var s).eval (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = (GExpr.var s).eval eenv aenv := by
    intro s hs; exact eval_var_cons s "i" hs _ eenv aenv
  have hidx : ∀ (nm : String),
      (GExpr.idx nm (GExpr.var "i")).eval (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = (GExpr.idx nm (GExpr.lit k)).eval eenv aenv := by
    intro nm; simp [GExpr.eval]
  refine gOnePrime_elab_cost _ lenv f (.var "i") _ MapExpr.idM rfl
    W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    (pAtN k - 1) (pAtN k) (k * psv + o1v) (k * psv + o3cv) (k * psv + o3bv) (k * psv + o4v)
    tanf tbar hanf hbar
    ((hcons "W1" rfl).trans hW1) ((hcons "w1" rfl).trans hw1) ((hcons "m" rfl).trans hmv)
    ((hcons "D" rfl).trans hDv) ((hcons "cl" rfl).trans hcl) ((hcons "w3" rfl).trans hw3)
    ((hcons "W3a" rfl).trans hWA) ((hcons "W3b" rfl).trans hWB) ((hcons "ell" rfl).trans hell)
    ((hcons "w4" rfl).trans hw4) ((hcons "W4" rfl).trans hW4) ((hcons "f" rfl).trans hfv)
    ((hcons "trunc" rfl).trans htr)
    ((hidx "Pm1").trans (hPm1 k hk)) ((hidx "Pmod").trans (hPmod k hk))
    ?_ ?_ ?_ ?_ hw1p hD2 hcl2 hw3p hw4p
  · show (GExpr.var "i").eval _ aenv * (GExpr.var "primeStride").eval _ aenv
        + (GExpr.var "offL1").eval _ aenv = k * psv + o1v
    rw [hiv, (hcons "primeStride" rfl).trans hps, (hcons "offL1" rfl).trans ho1]
  · show (GExpr.var "i").eval _ aenv * (GExpr.var "primeStride").eval _ aenv
        + (GExpr.var "offL3c").eval _ aenv = k * psv + o3cv
    rw [hiv, (hcons "primeStride" rfl).trans hps, (hcons "offL3c" rfl).trans ho3c]
  · show (GExpr.var "i").eval _ aenv * (GExpr.var "primeStride").eval _ aenv
        + (GExpr.var "offL3b").eval _ aenv = k * psv + o3bv
    rw [hiv, (hcons "primeStride" rfl).trans hps, (hcons "offL3b" rfl).trans ho3b]
  · show (GExpr.var "i").eval _ aenv * (GExpr.var "primeStride").eval _ aenv
        + (GExpr.var "offL4").eval _ aenv = k * psv + o4v
    rw [hiv, (hcons "primeStride" rfl).trans hps, (hcons "offL4" rfl).trans ho4]

end FormalRV.Audit.Gidney2025.ResourceProof
