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

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gApproxModexp`'s CIRCUIT HALF** — the mask cascade, `P` primes, and the tail.

⚠ FUEL `f + 58`, FLOOR FROM THE PARSE: body at `F₀−1`, `scatterBand` at `F₀−2`, and BOTH `gPrimes`
and `tailAfterPrimes` at `F₀−3` (they are the two children of the same innermost `.seq`).  The
three demands are `3`, `55`, `25`; the three floors `5`, **`58`**, `28`.

⚠ `tailAfterPrimes`'s ARGUMENT IS THE RECORD BASE, NOT THE CUBE OFFSET.  Its `tOff` is
`P·primeStride` read off the surrounding environment — which is why `htv` is a hypothesis about
`(.mul (.var "P") (.var "primeStride"))` and the twelve-line `cb + …` argument the artifact writes
at the call site moves NO key. -/
theorem gApproxModexp_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v : Nat)
    (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hmb : (GExpr.var "maskBits").eval eenv aenv = mbv)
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
    (hw12 : 2 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v) :
    (elabAt gGadgets aenv (f + 58) eenv (Circ.call "gApproxModexp" [cbE] mm)).costN? 0 lenv aenv
      = some (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                psv o1v o3bv o3cv o4v tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gApproxModexp_defines
  have hsub : d.body.substE (d.params.zip ([cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = approxBody (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact approxBody_substE _
  have htv : (GExpr.mul (GExpr.var "P") (GExpr.var "primeStride")).eval eenv aenv = Pv * psv := by
    show (GExpr.var "P").eval eenv aenv * (GExpr.var "primeStride").eval eenv aenv = _
    rw [hP, hps]
  rw [show f + 58 = (f + 57) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 57) eenv hfind [cbE] hm, hsub]
  simp only [approxBody]
  exact FormalRV.QParamSpec.Grover.cost_seq
    (scatterBand_elab_cost eenv lenv (f + 53) MapExpr.idM rfl mbv hmb)
    (FormalRV.QParamSpec.Grover.cost_seq
      (gPrimes_elab_cost eenv lenv f _ MapExpr.idM rfl
        Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v
        tanf tbar hanf hbar hP hW1 hw1 hmv hDv hcl hw3 hWA hWB hell hw4 hW4 hfv htr hps
        ho1 ho3b ho3c ho4 hPm1 hPmod (by omega) hD2 hcl2 hw3p hw4p)
      (tailAfterPrimes_elab_cost eenv lenv (f + 30) _ MapExpr.idM rfl
        W1v w1v mv Dv (Pv * psv) tanf tbar hanf hbar hW1 hw1 hmv hDv htv
        (by omega) (by omega) hD2))

/-! ### §32e THE SPEC HALF — the three `Approx` lines, off the parse

★ **THE Σ IS THE WHOLE POINT.**  `toffApprox(nP) = (Σ i < nP . toffOnePrime(i)) + toffTail(…)`,
and the CIRCUIT side is `cost_call_forRange_sum_bdd`'s field-wise `Σ` over the same range.  The two
`Σ`s are the same function of `i` term for term — which is exactly what §31b's `Ctx`-GENERAL
`*OnePrime_app_value` lemmas buy: a `Ctx`-pinned value lemma cannot be spent under a binder. -/

/-- ⚠ DEV-ONLY SHIM — `private` in `ResourceProof.lean`.  DELETED ON MERGE. -/
theorem evalF_sum_fin' (f : Nat) (c : Ctx) (v : String) (bd bo : SExpr)
    (n : Nat) (g : Nat → Nat) (hn : toN (SExpr.evalF gDefs f c bd) = n)
    (hpt : ∀ j, j < n → SExpr.evalF gDefs f (c.withVar v ((j : ℕ) : ℂ)) bo = ((g j : ℕ) : ℂ)) :
    SExpr.evalF gDefs f c (.sum v bd bo) = ((∑ j ∈ Finset.range n, g j : ℕ) : ℂ) := by
  rw [evalF_sum_nat gDefs f c v bd bo n g hn hpt, Meaning.sum_map_range_eq_finset_sum]

qparmspec_def gApproxReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gApproxModexp"

theorem gApproxModexp_resource_is_the_parse :
    gApproxReq.resource =
      [ (ResKey.toffoli, .app "toffApprox" [.var "P"])
      , (ResKey.t, .mul (.lit 7) (.app "toffApprox" [.var "P"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measApprox" [.var "P"])
      , (ResKey.clifford, .app "cliffApprox" [.var "P"]) ] := rfl

theorem gToffApprox_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffApprox") = some ("toffApprox", d)
      ∧ d.params = ["nP"]
      ∧ d.body =
          SExpr.add
            (SExpr.sum "i" (.var "nP") (SExpr.app "toffOnePrime" [.var "i"]))
            (SExpr.app "toffTail" [SExpr.mul (.var "nP") (.var "primeStride")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasApprox_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measApprox") = some ("measApprox", d)
      ∧ d.params = ["nP"]
      ∧ d.body =
          SExpr.add
            (SExpr.sum "i" (.var "nP") (SExpr.app "measOnePrime" [.var "i"]))
            (SExpr.app "measTail" [SExpr.mul (.var "nP") (.var "primeStride")]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ `maskBits` IS THE FIRST SUMMAND AND IT IS THE `scatterBand` CASCADE.  The parse associates
    as `(maskBits + Σ) + cliffTail`, the circuit ledger as `maskBits + (Σ + cliffTail)`; the two
    are equal and NOT syntactically so, which is why the `clifford` arm ends in `omega`. -/
theorem gCliffApprox_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffApprox") = some ("cliffApprox", d)
      ∧ d.params = ["nP"]
      ∧ d.body =
          SExpr.add
            (SExpr.add (.var "maskBits")
              (SExpr.sum "i" (.var "nP") (SExpr.app "cliffOnePrime" [.var "i"])))
            (SExpr.app "cliffTail" [SExpr.mul (.var "nP") (.var "primeStride")]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ TWENTY-TWO VARIABLES AND TWO ARRAY CHANNELS.  ⚠ NO `i`: the loop index is BOUND by the `Σ`
    here, unlike `gCtxOP` where it is `gOnePrime`'s own formal. -/
noncomputable def gCtxAM (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [ ("maskBits", mbv), ("P", Pv), ("W1", W1v), ("w1", w1v), ("m", mv), ("D", Dv), ("cl", clv)
      , ("w3", w3v), ("W3a", W3av), ("W3b", W3bv), ("ell", eLv + 1), ("w4", w4v)
      , ("W4", W4v), ("f", eFv + 1), ("trunc", trv), ("primeStride", psv)
      , ("offL1", o1v), ("offL3a", o3av), ("offL3b", o3bv), ("offL3c", o3cv)
      , ("offL4", o4v) ] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxAM_vars (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("maskBits", ((mbv : ℕ) : ℂ)), ("P", ((Pv : ℕ) : ℂ))
      , ("W1", ((W1v : ℕ) : ℂ)), ("w1", ((w1v : ℕ) : ℂ)), ("m", ((mv : ℕ) : ℂ))
      , ("D", ((Dv : ℕ) : ℂ)), ("cl", ((clv : ℕ) : ℂ)), ("w3", ((w3v : ℕ) : ℂ))
      , ("W3a", ((W3av : ℕ) : ℂ)), ("W3b", ((W3bv : ℕ) : ℂ)), ("ell", (((eLv + 1 : ℕ)) : ℂ))
      , ("w4", ((w4v : ℕ) : ℂ)), ("W4", ((W4v : ℕ) : ℂ)), ("f", (((eFv + 1 : ℕ)) : ℂ))
      , ("trunc", ((trv : ℕ) : ℂ)), ("primeStride", ((psv : ℕ) : ℂ))
      , ("offL1", ((o1v : ℕ) : ℂ)), ("offL3a", ((o3av : ℕ) : ℂ))
      , ("offL3b", ((o3bv : ℕ) : ℂ)), ("offL3c", ((o3cv : ℕ) : ℂ))
      , ("offL4", ((o4v : ℕ) : ℂ)) ] := rfl

theorem gCtxAM_arrs (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxAM]

set_option maxHeartbeats 1000000 in
/-- ★ `toffApprox(P)` — `P` identical per-prime Toffoli counts plus the tail's.

⚠ THE FUEL IS FIXED BY `specCostOK … 64 …`: the `toffApprox` peel puts the body at `63`, so the
`Σ`'s cell instantiates `toffOnePrime_app_value` at `58 + 5` and the tail at `59 + 4`. -/
theorem toffApprox_evalF (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs 64
        (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "toffApprox" [.var "P"])
      = ((((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
              psv o1v o3bv o3cv o4v tanf tbar).toff + tailToffN W1v w1v Dv : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffApprox_lookup
  set c0 : Ctx := gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "toffApprox" "toffApprox" [SExpr.var "P"] d hfind, hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["nP"].zip ([SExpr.var "P"].map (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hnP : c1.lookupVar "nP" = ((Pv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxAM_vars]
  have hW1 : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw1 : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hDD : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hcl : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw3 : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hWA : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hWB : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hell : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw4 : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hW4 : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hfv : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  refine evalF_add_nat gDefs 63 c1 _ _ _ _ ?_
    (toffTail_app_value 59 c1 _ W1v w1v Dv hW1 hw1 hDD (by omega))
  refine evalF_sum_fin' 63 c1 "i" _ _ Pv
    (fun k => (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3bv o3cv o4v tanf tbar k).toff) ?_ ?_
  · rw [evalF_var_any, hnP]; exact toN_of_natCast _
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have hup : ∀ (s : String), ("i" == s) = false → c2.lookupVar s = c1.lookupVar s := by
      intro s hs; rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hs]
    exact toffOnePrime_app_value 58 c2 _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      (pAtN j - 1) (pAtN j) (j * psv + o1v) (j * psv + o3cv) (j * psv + o3bv) (j * psv + o4v)
      tanf tbar ((hup "W1" rfl).trans hW1) ((hup "w1" rfl).trans hw1) ((hup "D" rfl).trans hDD)
      ((hup "cl" rfl).trans hcl) ((hup "w3" rfl).trans hw3) ((hup "W3a" rfl).trans hWA)
      ((hup "W3b" rfl).trans hWB) ((hup "ell" rfl).trans hell) ((hup "w4" rfl).trans hw4)
      ((hup "W4" rfl).trans hW4) ((hup "f" rfl).trans hfv) (by omega) hcl2 hclD hWa

set_option maxHeartbeats 1000000 in
/-- ★ `measApprox(P)` — the same shape. -/
theorem measApprox_evalF (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs 64
        (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "measApprox" [.var "P"])
      = ((((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
              psv o1v o3bv o3cv o4v tanf tbar).meas + tailMeasN W1v w1v Dv : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasApprox_lookup
  set c0 : Ctx := gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "measApprox" "measApprox" [SExpr.var "P"] d hfind, hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["nP"].zip ([SExpr.var "P"].map (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hnP : c1.lookupVar "nP" = ((Pv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxAM_vars]
  have hW1 : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw1 : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hDD : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hcl : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw3 : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hWA : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hWB : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hell : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw4 : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hW4 : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hfv : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  refine evalF_add_nat gDefs 63 c1 _ _ _ _ ?_
    (measTail_app_value 59 c1 _ W1v w1v Dv hW1 hw1 hDD (by omega))
  refine evalF_sum_fin' 63 c1 "i" _ _ Pv
    (fun k => (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3bv o3cv o4v tanf tbar k).meas) ?_ ?_
  · rw [evalF_var_any, hnP]; exact toN_of_natCast _
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have hup : ∀ (s : String), ("i" == s) = false → c2.lookupVar s = c1.lookupVar s := by
      intro s hs; rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hs]
    exact measOnePrime_app_value 58 c2 _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      (pAtN j - 1) (pAtN j) (j * psv + o1v) (j * psv + o3cv) (j * psv + o3bv) (j * psv + o4v)
      tanf tbar ((hup "W1" rfl).trans hW1) ((hup "w1" rfl).trans hw1) ((hup "D" rfl).trans hDD)
      ((hup "cl" rfl).trans hcl) ((hup "w3" rfl).trans hw3) ((hup "W3a" rfl).trans hWA)
      ((hup "W3b" rfl).trans hWB) ((hup "ell" rfl).trans hell) ((hup "w4" rfl).trans hw4)
      ((hup "W4" rfl).trans hW4) ((hup "f" rfl).trans hfv) (by omega) hcl2 hclD hWa

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ `cliffApprox(P)` — the ONE line that reads the primes, `P` times over.

⚠⚠ `hclbig : 65171 ≤ 2^cl` REPLACES A `∀ i < P` PRECONDITION.  `spec gOnePrime` demands
`pAt(i) - 1 < 2^cl` at each `i`; `pAtN_le` says every `pAt(i)` is at most `65171`, so ONE scalar
conjunct discharges all `P` of them.  That is not a weakening — it is strictly stronger than the
family, and it is what makes the caller's precondition a SCALAR the pre-flight could in principle
search for. -/
theorem cliffApprox_evalF (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hclbig : 65171 ≤ 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SExpr.evalF gDefs 64
        (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "cliffApprox" [.var "P"])
      = ((((mbv + (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                     psv o1v o3bv o3cv o4v tanf tbar).cliff)
            + tailCliffN W1v w1v mv Dv (Pv * psv) tanf tbar : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffApprox_lookup
  set c0 : Ctx := gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "cliffApprox" "cliffApprox" [SExpr.var "P"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["nP"].zip ([SExpr.var "P"].map (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hnP : c1.lookupVar "nP" = ((Pv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxAM_vars]
  have hmb : c1.lookupVar "maskBits" = ((mbv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hW1 : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw1 : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hmm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hDD : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hcl : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw3 : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hWA : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hWB : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hell : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw4 : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hW4 : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hfv : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have htr : c1.lookupVar "trunc" = ((trv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hps : c1.lookupVar "primeStride" = ((psv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have ho1 : c1.lookupVar "offL1" = ((o1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have ho3a : c1.lookupVar "offL3a" = ((o3av : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have ho3b : c1.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have ho3c : c1.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have ho4 : c1.lookupVar "offL4" = ((o4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by
    intro j; rw [hc1]
    exact (gCtxAM_arrs dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar j).1
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
    intro j; rw [hc1]
    exact (gCtxAM_arrs dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar j).2
  have hT : SExpr.evalF gDefs 62 c1 (SExpr.mul (.var "nP") (.var "primeStride"))
      = (((Pv * psv : ℕ)) : ℂ) :=
    evalF_mul_nat gDefs 62 c1 _ _ Pv psv (by rw [evalF_var_any, hnP])
      (by rw [evalF_var_any, hps])
  refine evalF_add_nat gDefs 63 c1 _ _ _ _ ?_
    (cliffTail_app_value 57 c1 _ W1v w1v mv Dv (Pv * psv) tanf tbar hanf1 hbar1 hW1 hw1 hmm hDD
      hT hD2 hm2)
  refine evalF_add_nat gDefs 63 c1 _ _ _ _ (by rw [evalF_var_any, hmb]) ?_
  refine evalF_sum_fin' 63 c1 "i" _ _ Pv
    (fun k => (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3bv o3cv o4v tanf tbar k).cliff) ?_ ?_
  · rw [evalF_var_any, hnP]; exact toN_of_natCast _
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have hup : ∀ (s : String), ("i" == s) = false → c2.lookupVar s = c1.lookupVar s := by
      intro s hs; rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hs]
    have hupA : ∀ (nm : String) (k : Nat), c2.lookupArr nm k = c1.lookupArr nm k := by
      intro nm k; rw [hc2]; simp [Ctx.withVar, Ctx.lookupArr]
    have hiv : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    exact cliffOnePrime_app_value 56 c2 _ j W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v (pAtN j - 1) (pAtN j) tanf tbar
      (fun k => (hupA "Tanf" k).trans (hanf1 k)) (fun k => (hupA "Tbar" k).trans (hbar1 k))
      (by rw [evalF_var_any, hiv])
      ((hup "W1" rfl).trans hW1) ((hup "w1" rfl).trans hw1) ((hup "m" rfl).trans hmm)
      ((hup "D" rfl).trans hDD) ((hup "cl" rfl).trans hcl) ((hup "w3" rfl).trans hw3)
      ((hup "W3a" rfl).trans hWA) ((hup "W3b" rfl).trans hWB) ((hup "ell" rfl).trans hell)
      ((hup "w4" rfl).trans hw4) ((hup "W4" rfl).trans hW4) ((hup "f" rfl).trans hfv)
      ((hup "trunc" rfl).trans htr) ((hup "primeStride" rfl).trans hps)
      ((hup "offL1" rfl).trans ho1) ((hup "offL3a" rfl).trans ho3a)
      ((hup "offL3b" rfl).trans ho3b) ((hup "offL3c" rfl).trans ho3c)
      ((hup "offL4" rfl).trans ho4) rfl rfl hD2 hm2 hcl2 hclD
      (lt_of_lt_of_le (by have := pAtN_le j; omega) hclbig) hWa hWb

/-! ### §32g THE FIVE KEYS OF `approxCost`, AND THE BLOCK

★ `scatterBandCost mbv` is `{ cliff := mbv }` — every other key defaults to `0`, so the mask
cascade moves the `clifford` column and nothing else.  That is the artifact's own line: `cliffApprox`
opens with `maskBits +` and `toffApprox`/`measApprox` do not. -/

theorem approxCost_toff (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v tanf tbar).toff
      = (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3bv o3cv o4v tanf tbar).toff + tailToffN W1v w1v Dv := by
  simp [approxCost, scatterBandCost, tailCost, FormalRV.QParamSpec.Grover.cost_add_eq]

theorem approxCost_meas (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v tanf tbar).meas
      = (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3bv o3cv o4v tanf tbar).meas + tailMeasN W1v w1v Dv := by
  simp [approxCost, scatterBandCost, tailCost, FormalRV.QParamSpec.Grover.cost_add_eq]

/-- ⚠ THE ASSOCIATION DIFFERS FROM THE PARSE'S.  The `define` writes `(maskBits + Σ) + cliffTail`;
    the ledger nests as `maskBits + (Σ + cliffTail)`.  Equal, not syntactically so. -/
theorem approxCost_cliff (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v tanf tbar).cliff
      = (mbv + (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                  psv o1v o3bv o3cv o4v tanf tbar).cliff)
        + tailCliffN W1v w1v mv Dv (Pv * psv) tanf tbar := by
  simp [approxCost, scatterBandCost, tailCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  omega

/-- ★ `rot = 0` ON EVERY PRIME AND ON THE TAIL, SO ON THE WHOLE BLOCK.  ⚠ The vents are CZs. -/
theorem approxCost_rot (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v tanf tbar).rot = 0 := by
  simp only [approxCost, scatterBandCost, tailCost, primesCost, onePrimeAt,
    FormalRV.QParamSpec.Grover.cost_add_eq]
  rw [Finset.sum_congr rfl (fun k _ => onePrimeCost_rot_eq W1v w1v mv Dv clv w3v W3av W3bv eLv
    w4v W4v eFv trv (pAtN k - 1) (pAtN k) (k * psv + o1v) (k * psv + o3cv) (k * psv + o3bv)
    (k * psv + o4v) tanf tbar)]
  simp

/-- ★ `t = 7·toff` SURVIVES THE `Σ` — `Finset.mul_sum` is the whole content. -/
theorem approxCost_t (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v tanf tbar).t
      = 7 * (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
               psv o1v o3bv o3cv o4v tanf tbar).toff := by
  simp only [approxCost, scatterBandCost, tailCost, primesCost, onePrimeAt,
    FormalRV.QParamSpec.Grover.cost_add_eq]
  rw [Finset.sum_congr rfl (fun k _ => onePrimeCost_t_eq W1v w1v mv Dv clv w3v W3av W3bv eLv
    w4v W4v eFv trv (pAtN k - 1) (pAtN k) (k * psv + o1v) (k * psv + o3cv) (k * psv + o3bv)
    (k * psv + o4v) tanf tbar), ← Finset.mul_sum]
  ring

/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED.

⚠⚠⚠ **SEVEN OF THESE HYPOTHESES ARE *NOT* IN `spec gApproxModexp`'s OWN `requires`.**  `hD2` and
`hm2` are (`2 ≤ D`, `W1*w1 < m + w1`); `hcl2`, `hclD`, `hclbig`, `hWa`, `hWb` are NOT.  They are
`spec gOnePrime`'s, and this block calls `gOnePrime` `P` times.  See §32j. -/
theorem gApproxModexp_R_count_parsed (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv
    trv psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hclbig : 65171 ≤ 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    specCostOK gApproxReq gDefs 64
      (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v tanf tbar)
      (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3bv o3cv o4v tanf tbar) := by
  intro key val hmem
  rw [gApproxModexp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF gDefs 64
      (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v tanf tbar)
      (.app "toffApprox" [.var "P"])
      = (((approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             psv o1v o3bv o3cv o4v tanf tbar).toff : ℕ) : ℂ) := by
    rw [approxCost_toff]
    exact toffApprox_evalF dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hcl2 hclD hWa
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    exact congrArg _ (approxCost_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · refine toI_of_natCast_eq ?_
    rw [evalF_lit_any]
    exact congrArg _ (approxCost_rot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · refine toI_of_natCast_eq ?_
    rw [approxCost_meas]
    exact measApprox_evalF dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hcl2 hclD hWa
  · refine toI_of_natCast_eq ?_
    rw [approxCost_cliff]
    exact cliffApprox_evalF dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hm2 hcl2 hclD hclbig hWa hWb

/-! ### §32h ★★★★★★ **`gApproxModexp` — THE TWENTY-FOURTH COLUMN, WELDED** -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gApproxModexp`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, at ABSTRACT widths, over `P` whole primes and a tail.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits; no Clifford, T or measurement column exists in the paper. -/
theorem gApproxModexp_R_count_parsed_holds
    (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
     psv o1v o3av o3bv o3cv o4v cbv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hmb : (GExpr.var "maskBits").eval env aenv = mbv)
    (hP : (GExpr.var "P").eval env aenv = Pv)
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
    (hPm1 : ∀ k, k < Pv → (GExpr.idx "Pm1" (GExpr.lit k)).eval env aenv = pAtN k - 1)
    (hPmod : ∀ k, k < Pv → (GExpr.idx "Pmod" (GExpr.lit k)).eval env aenv = pAtN k)
    (hw12 : 2 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v)
    (hm2 : W1v * w1v < mv + w1v) (hclD : clv ≤ Dv) (hclbig : 65171 ≤ 2 ^ clv)
    (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 58) env (Circ.call "gApproxModexp" [.lit cbv] mm))
      gApproxReq gDefs 64
      (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v tanf tbar) :=
  Meaning.SpecCost.intro
    (gApproxModexp_elab_cost env env off (.lit cbv) mm hm
      mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v
      tanf tbar hanf hbar hmb hP hW1 hw1 hmv hDv hcl hw3 hWA hWB hell hw4 hW4 hfv htr hps
      ho1 ho3b ho3c ho4 hPm1 hPmod hw12 hD2 hcl2 hw3p hw4p)
    (gApproxModexp_R_count_parsed dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hm2 hcl2 hclD hclbig hWa hWb)

/-! ### §32i ⚠⚠ THE CONTROLS -/

/-- ★ THE WITNESS ENVIRONMENT.  ⚠ `P = 2`, NOT `1`, AND NOT BY ACCIDENT: `cliffOnePrime(i)` reads
    `pAt(i)`, and `pAt(0) = 35597 ≠ 44071 = pAt(1)`, so at `P = 2` the `clifford` Σ is a sum of TWO
    DIFFERENT terms.  At `P = 1` a ledger that had dropped the `i`-dependence entirely would still
    match. -/
def gAMEnv : VarEnv :=
  [ ("maskBits", 1), ("P", 2)
  , ("W1", 1), ("w1", 2), ("m", 2), ("D", 17), ("cl", 16)
  , ("w3", 2), ("W3a", 8), ("W3b", 8), ("ell", 16), ("w4", 2), ("W4", 1), ("f", 2)
  , ("trunc", 4), ("primeStride", 8192)
  , ("offL1", 0), ("offL3a", 1024), ("offL3b", 2048), ("offL3c", 3072), ("offL4", 4096) ]

/-- ⚠⚠ **`Pmod` AND `Pm1` ARE `pAt` AND `pAt − 1` HERE, AND THAT IS THE PRECONDITION, NOT A
    CONVENIENCE.**  `spec gOnePrime`'s conjuncts 4 and 5 say exactly this; `spec gApproxModexp`
    does not say it, which is why it is a hypothesis of the theorem above and a table here. -/
def gAMArr : ArrEnv :=
  [ ("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)
  , ("Pmod", pAtN), ("Pm1", fun k => pAtN k - 1) ]

/-- ⚠⚠⚠ **ANTI-VACUITY, AT A POINT WHERE ALL 24 CONJUNCTS OF `spec gApproxModexp`'s OWN `requires`
    HOLD — AND ALL 9 OF ITS CALLEE'S THAT IT DOES NOT STATE.**

`python scripts/ProbeG25OnePrimeAdmissible.py --approx` prints both lists, labelled, at

    P = 2  maskBits = 1  D = 17  cl = 16  ell = 16  w3 = 2  W3a = 8  W3b = 8
    w1 = 2  W1 = 1  m = 2  w4 = 2  W4 = 1  f = 2
    expBase 0  dlogBase 2  accBase 59  resBase 71  helpBase 125  addrBase 179
    ppBase 187  top 203  cb 0  recBase 27295  recTop 27345  dim 27345

and reports **33 of 33 TRUE — 24 from the block's OWN `requires`, 9 from its CALLEE's and ABSENT
from its own**.  `--i 1` separately confirms `spec gOnePrime` is ADMISSIBLE at the SECOND prime,
both `∀`-conjuncts over their own full range — so the chain is real at every link this witness
uses, not only at `i = 0`.

★ **`spec gApproxModexp` HAS NO BINDER PREFIX** — the block opens straight into `requires`.
Checked, not assumed.

⚠ `P = 2` AND `D > cl` AND `W3a > 2` ARE ALL LOAD-BEARING.  `P = 1` would let a ledger that
dropped `cliffOnePrime`'s `i`-dependence pass; `D = cl` empties the `gLoop2`/`gUnloop2` loops;
`W3a = 2` empties the `gLoop3`/`gUnloop3` round loops. -/
theorem gApproxModexp_column_is_satisfiable :
    SpecCost gAMEnv gAMArr
      (elabAt gGadgets gAMArr (0 + 58) gAMEnv
        (Circ.call "gApproxModexp" [.lit 0] MapExpr.idM))
      gApproxReq gDefs 64
      (gCtxAM 27345 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 1024 2048 3072 4096
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gApproxModexp_R_count_parsed_holds 27345 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4
    8192 0 1024 2048 3072 4096 0
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) gAMEnv 0 gAMArr MapExpr.idM rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun k _ => rfl) (fun k _ => rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gApproxModexp_unelaborated_call_refuses_to_price (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv (Circ.call "gApproxModexp" [.lit 0] MapExpr.idM) = none :=
  rfl

set_option maxHeartbeats 8000000 in
/-- ★★★ **THE WITNESS PRICES SOMETHING, AND HERE IS WHAT.**  Measured off this ledger at the
    admissible `P = 2` point, then written down.

★ `18363 = 2·9173 + 17` — twice §31's per-prime Toffoli count plus `tailToffN 1 2 17`, and
`128541 = 7·18363`.  A `t` key that had drifted on the TAIL alone (which §31 cannot see) would
fail here. -/
theorem gApproxModexp_witness_cost :
    (approxCost 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).toff = 18363
  ∧ (approxCost 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).t = 128541
  ∧ (approxCost 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).meas = 27391
  ∧ (approxCost 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).rot = 0
  ∧ (approxCost 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 366326 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [approxCost, primesCost, onePrimeAt, scatterBandCost, tailCost,
        FormalRV.QParamSpec.Grover.cost_add_eq]
      decide

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **THE `Σ` REALLY VARIES WITH `i` — AND THIS IS THE CONTROL `P = 1` COULD NOT BE.**

`cliffOnePrime(i)` reads `pAt(i)` in four places and three `i·primeStride + off…` cube offsets.
At the witness the two primes cost **182813** and **183105** Cliffords: DIFFERENT numbers.  A
ledger that had collapsed `Σ i < P . cliffOnePrime(i)` to `P · cliffOnePrime(0)` — the single most
likely way to get a prime-indexed sum wrong, and the shape `toffApprox` and `measApprox` genuinely
DO have — would give `365626` here and fail.

⚠ The `toffoli` and `meas` keys are NOT protected by this: `toffOnePrime` and `measOnePrime` do not
read `i` at all, so for those two keys the collapse is CORRECT and this control says nothing.
That asymmetry is the artifact's, not ours, and it is why the control is stated on `clifford`. -/
theorem gApproxModexp_sum_is_not_a_product :
    (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 0).cliff = 182813
  ∧ (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 1).cliff = 183105
  ∧ (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 0).cliff
      ≠ (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
           (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 1).cliff := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [onePrimeAt, onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
      decide

end FormalRV.Audit.Gidney2025.ResourceProof
