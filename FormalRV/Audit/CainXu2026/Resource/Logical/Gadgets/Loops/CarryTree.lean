import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Composites

/-!
# CainXu2026 resource proof: the carry tree

The columns of `qclaCarry` and `qclaCarryInv`. The `.prog` writes Draper's weight `w(n)` as
`popCount(n, n)`, which `BasisRail` shows is `binWeight n`, and the three round sums are stated
additively so they cross `toI` into ℤ with no side condition (`wgt_value`, `pToff_value`,
`gToff_value`, `cToff_value`, `carryToff_value`). The three-deep nest with a varying trip count
needs no new induction: the level and round-family pricing lemmas (`qclaPLevel_elab_cost`,
`qclaPRounds_elab_cost`, ...) apply `Grover.cost_call_forRange_sum` at a cell that is itself a
priced call, giving `qclaCarry_elab_cost` and `qclaCarryInv_elab_cost`, and the columns
`qclaCarry_R_count_parsed_holds` and `qclaCarryInv_R_count_parsed_holds`, with anti-vacuity
checks and a fuel control.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- `Binding` carries `ctxOf`; without it `cxCtx` would elaborate to an auto-bound implicit and
-- the theorems would be about nothing, which is why `autoImplicit` is off.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)

/-! ## §15 The carry tree — `qclaCarry` and `qclaCarryInv`, and both blockers discharged

§10 named exactly two blockers on this family and was right about both.

**(a) The weight identity, inside `evalF`.**  The `.prog` is forced to write Draper's `w(n)` as
`define wgt(n) = popCount(n, n)` — that is the only popcount the grammar has — while the circuit
produces a Σ of shifts.  `BasisRail` §8b″ now supplies the missing halves: `popCount n n` is
`binWeight n` (`wgt_eq_binWeight`), and the three round sums in additive form (`draperPSum` /
`draperGSum` / `draperCSum`).  §15f spends them inside `SExpr.evalF`.  They are stated additively
(`A + w(n) + lg = n`, never `A = n − w(n) − lg`) because a `resource` line is read through `toI`
into ℤ and the additive form crosses that boundary with no side condition.

**(b) A three-deep nest with a varying trip count.**  `qclaCarry` → `qclaPRounds` (loop over `s`)
→ `qclaPLevel` (loop `1 ≤ r < n//2^s`, trip count varying with the outer index) → `ite` → `CCX`.
No new induction.  `Grover.cost_call_forRange_sum` is applied at a cell that is itself a call
whose own loop rule has already been discharged (§15c), and the descending families go through
`Grover.cost_unrollDown_sum` exactly as §14d does.  The only new arithmetic is §15a's re-indexing.

The nine carry-tree internals ship with **no `spec`** by design (`ProgramProof.lean` header), so
none of them gets a column.  What they get here is a pricing lemma — a fact about `Circ.costN?`,
not about a parsed obligation — and that distinction is why §15c/§15d are not columns.

And the two columns are about the elaborated call, welded, like every column above: the subject
is `elabAt cxGadgets` of the gadget's own call at polymorphic fuel, and the obligation is the
artifact's own `resource` line read off disk by `qparmspec_def`. -/

open FormalRV.QParamSpec.BasisRail
  (binWeight wgt_eq_binWeight log_eq_of_pow_le draperPSum draperGSum draperCSum)

/-! ### §15a The `*_defines` pins — `rfl` against `cxGadgets`

Transcribed from the parse, not from the `.prog` text: the
wire arithmetic below is what the reader produced, and a hand-written look-alike would not close
by `rfl`.  The placement is `MapExpr.gen (.var "#i")` — `@ id()` parses to the generator form
(§12d records the same trap). -/
theorem qclaPLevel_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaPLevel" = some d
      ∧ d.params = ["n", "qb", "st", "qx", "s"]
      ∧ d.body =
          Circ.forRange "r" (GExpr.lit 1) (GExpr.div (GExpr.var "n") (GExpr.pow (GExpr.lit 2)
            (GExpr.var "s"))) (Circ.ite (GPred.isZero (GExpr.sub (GExpr.var "s") (GExpr.lit
            1))) (Circ.CCX (GExpr.add (GExpr.var "qb") (GExpr.mul (GExpr.var "st") (GExpr.mul
            (GExpr.lit 2) (GExpr.var "r")))) (GExpr.add (GExpr.var "qb") (GExpr.mul (GExpr.var
            "st") (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "r")) (GExpr.lit 1))))
            (GExpr.add (GExpr.sub (GExpr.add (GExpr.var "qx") (GExpr.var "n")) (GExpr.div
            (GExpr.var "n") (GExpr.pow (GExpr.lit 2) (GExpr.sub (GExpr.var "s") (GExpr.lit
            1))))) (GExpr.var "r"))) (Circ.CCX (GExpr.add (GExpr.sub (GExpr.add (GExpr.var
            "qx") (GExpr.var "n")) (GExpr.div (GExpr.var "n") (GExpr.pow (GExpr.lit 2)
            (GExpr.sub (GExpr.var "s") (GExpr.lit 2))))) (GExpr.mul (GExpr.lit 2) (GExpr.var
            "r"))) (GExpr.add (GExpr.add (GExpr.sub (GExpr.add (GExpr.var "qx") (GExpr.var
            "n")) (GExpr.div (GExpr.var "n") (GExpr.pow (GExpr.lit 2) (GExpr.sub (GExpr.var
            "s") (GExpr.lit 2))))) (GExpr.mul (GExpr.lit 2) (GExpr.var "r"))) (GExpr.lit 1))
            (GExpr.add (GExpr.sub (GExpr.add (GExpr.var "qx") (GExpr.var "n")) (GExpr.div
            (GExpr.var "n") (GExpr.pow (GExpr.lit 2) (GExpr.sub (GExpr.var "s") (GExpr.lit
            1))))) (GExpr.var "r")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaGLevel_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaGLevel" = some d
      ∧ d.params = ["n", "qb", "st", "qz", "qx", "s"]
      ∧ d.body =
          Circ.forRange "r" (GExpr.lit 0) (GExpr.div (GExpr.var "n") (GExpr.pow (GExpr.lit 2)
            (GExpr.var "s"))) (Circ.ite (GPred.isZero (GExpr.sub (GExpr.var "s") (GExpr.lit
            1))) (Circ.CCX (GExpr.add (GExpr.add (GExpr.var "qz") (GExpr.mul (GExpr.lit 2)
            (GExpr.var "r"))) (GExpr.lit 1)) (GExpr.add (GExpr.var "qb") (GExpr.mul (GExpr.var
            "st") (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "r")) (GExpr.lit 1))))
            (GExpr.add (GExpr.add (GExpr.var "qz") (GExpr.mul (GExpr.lit 2) (GExpr.var "r")))
            (GExpr.lit 2))) (Circ.CCX (GExpr.add (GExpr.add (GExpr.var "qz") (GExpr.mul
            (GExpr.pow (GExpr.lit 2) (GExpr.var "s")) (GExpr.var "r"))) (GExpr.pow (GExpr.lit
            2) (GExpr.sub (GExpr.var "s") (GExpr.lit 1)))) (GExpr.add (GExpr.add (GExpr.sub
            (GExpr.add (GExpr.var "qx") (GExpr.var "n")) (GExpr.div (GExpr.var "n") (GExpr.pow
            (GExpr.lit 2) (GExpr.sub (GExpr.var "s") (GExpr.lit 2))))) (GExpr.mul (GExpr.lit
            2) (GExpr.var "r"))) (GExpr.lit 1)) (GExpr.add (GExpr.var "qz") (GExpr.mul
            (GExpr.pow (GExpr.lit 2) (GExpr.var "s")) (GExpr.add (GExpr.var "r") (GExpr.lit
            1)))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaCLevel_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCLevel" = some d
      ∧ d.params = ["n", "qb", "st", "qz", "qx", "s"]
      ∧ d.body =
          Circ.forRange "r" (GExpr.lit 1) (GExpr.div (GExpr.add (GExpr.div (GExpr.var "n")
            (GExpr.pow (GExpr.lit 2) (GExpr.var "s"))) (GExpr.lit 1)) (GExpr.lit 2)) (Circ.ite
            (GPred.isZero (GExpr.var "s")) (Circ.CCX (GExpr.add (GExpr.var "qz") (GExpr.mul
            (GExpr.lit 2) (GExpr.var "r"))) (GExpr.add (GExpr.var "qb") (GExpr.mul (GExpr.var
            "st") (GExpr.mul (GExpr.lit 2) (GExpr.var "r")))) (GExpr.add (GExpr.add (GExpr.var
            "qz") (GExpr.mul (GExpr.lit 2) (GExpr.var "r"))) (GExpr.lit 1))) (Circ.CCX
            (GExpr.add (GExpr.var "qz") (GExpr.mul (GExpr.pow (GExpr.lit 2) (GExpr.add
            (GExpr.var "s") (GExpr.lit 1))) (GExpr.var "r"))) (GExpr.add (GExpr.sub (GExpr.add
            (GExpr.var "qx") (GExpr.var "n")) (GExpr.div (GExpr.var "n") (GExpr.pow (GExpr.lit
            2) (GExpr.sub (GExpr.var "s") (GExpr.lit 1))))) (GExpr.mul (GExpr.lit 2)
            (GExpr.var "r"))) (GExpr.add (GExpr.var "qz") (GExpr.mul (GExpr.pow (GExpr.lit 2)
            (GExpr.var "s")) (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "r")) (GExpr.lit
            1)))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaPRounds_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaPRounds" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qx"]
      ∧ d.body =
          Circ.forRange "s" (GExpr.lit 1) (GExpr.var "lg") (Circ.call "qclaPLevel" [GExpr.var
            "n", GExpr.var "qb", GExpr.var "st", GExpr.var "qx", GExpr.var "s"] (MapExpr.gen
            (GExpr.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaPRoundsInv_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaPRoundsInv" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qx"]
      ∧ d.body =
          Circ.forRangeDown "s" (GExpr.var "lg") (Circ.ite (GPred.nonzero (GExpr.var "s"))
            (Circ.call "qclaPLevel" [GExpr.var "n", GExpr.var "qb", GExpr.var "st", GExpr.var
            "qx", GExpr.var "s"] (MapExpr.gen (GExpr.var "#i"))) (Circ.skip)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaGRounds_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaGRounds" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.forRange "s" (GExpr.lit 1) (GExpr.add (GExpr.var "lg") (GExpr.lit 1))
            (Circ.call "qclaGLevel" [GExpr.var "n", GExpr.var "qb", GExpr.var "st", GExpr.var
            "qz", GExpr.var "qx", GExpr.var "s"] (MapExpr.gen (GExpr.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaGRoundsInv_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaGRoundsInv" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.forRangeDown "s" (GExpr.add (GExpr.var "lg") (GExpr.lit 1)) (Circ.ite
            (GPred.nonzero (GExpr.var "s")) (Circ.call "qclaGLevel" [GExpr.var "n", GExpr.var
            "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx", GExpr.var "s"] (MapExpr.gen
            (GExpr.var "#i"))) (Circ.skip)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaCRounds_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCRounds" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.forRangeDown "s" (GExpr.var "lg") (Circ.call "qclaCLevel" [GExpr.var "n",
            GExpr.var "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx", GExpr.var "s"]
            (MapExpr.gen (GExpr.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaCRoundsInv_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCRoundsInv" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.forRange "s" (GExpr.lit 0) (GExpr.var "lg") (Circ.call "qclaCLevel" [GExpr.var
            "n", GExpr.var "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx", GExpr.var
            "s"] (MapExpr.gen (GExpr.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaCarry_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCarry" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.seq (Circ.call "qclaPRounds" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb",
            GExpr.var "st", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i"))) (Circ.seq
            (Circ.call "qclaGRounds" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb", GExpr.var
            "st", GExpr.var "qz", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i"))) (Circ.seq
            (Circ.call "qclaCRounds" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb", GExpr.var
            "st", GExpr.var "qz", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i"))) (Circ.call
            "qclaPRoundsInv" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb", GExpr.var "st",
            GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i"))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaCarryInv_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCarryInv" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.seq (Circ.call "qclaPRounds" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb",
            GExpr.var "st", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i"))) (Circ.seq
            (Circ.call "qclaCRoundsInv" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb",
            GExpr.var "st", GExpr.var "qz", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i")))
            (Circ.seq (Circ.call "qclaGRoundsInv" [GExpr.var "n", GExpr.var "lg", GExpr.var
            "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx"] (MapExpr.gen (GExpr.var
            "#i"))) (Circ.call "qclaPRoundsInv" [GExpr.var "n", GExpr.var "lg", GExpr.var
            "qb", GExpr.var "st", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i"))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §15b The round sums, at the ℕ level -/

/-- `m` Toffolis, at the frozen leaf price `xCtrlCost 2 = { t := 7, toff := 1 }`. -/
def toffCost (m : Nat) : Cost := { t := 7 * m, toff := m }

def pLevelToff (n s : Nat) : Nat := n / 2 ^ s - 1
def gLevelToff (n s : Nat) : Nat := n / 2 ^ s
def cLevelToff (n s : Nat) : Nat := (n / 2 ^ s + 1) / 2 - 1

def pRoundsToffN (n lg : Nat) : Nat := ∑ k ∈ Finset.range (lg - 1), pLevelToff n (1 + k)
def gRoundsToffN (n lg : Nat) : Nat := ∑ k ∈ Finset.range lg, gLevelToff n (1 + k)
def cRoundsToffN (n lg : Nat) : Nat := ∑ k ∈ Finset.range lg, cLevelToff n k

def carryToffN (n lg : Nat) : Nat :=
  2 * pRoundsToffN n lg + gRoundsToffN n lg + cRoundsToffN n lg

def carryCost (n lg : Nat) : Cost := toffCost (carryToffN n lg)

theorem pRounds_add (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    pRoundsToffN n lg + binWeight n + lg = n := by
  rw [show pRoundsToffN n lg = ∑ k ∈ Finset.range (lg - 1), (n / 2 ^ (k + 1) - 1) from
    Finset.sum_congr rfl (fun k _ => by rw [pLevelToff, Nat.add_comm])]
  exact draperPSum n lg hlo hhi

theorem gRounds_add (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    gRoundsToffN n lg + binWeight n = n := by
  rw [show gRoundsToffN n lg = ∑ k ∈ Finset.range lg, n / 2 ^ (k + 1) from
    Finset.sum_congr rfl (fun k _ => by rw [gLevelToff, Nat.add_comm])]
  exact draperGSum n lg hlo hhi

theorem cRounds_add (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    cRoundsToffN n lg + lg + 1 = n :=
  draperCSum n lg hlo hhi

/-- The descending inverses skip trip `0` and are the same sum re-indexed. -/
theorem sum_skip_zero (h : Nat → Nat) : ∀ m,
    (∑ k ∈ Finset.range m, (if k = 0 then 0 else h k)) = ∑ k ∈ Finset.range (m - 1), h (1 + k) := by
  intro m
  cases m with
  | zero => simp
  | succ p =>
      rw [Finset.sum_range_succ', Nat.add_sub_cancel]
      have h0 : (if (0 : Nat) = 0 then (0 : Nat) else h 0) = 0 := ite_eq_left rfl
      rw [h0, Nat.add_zero]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_comm]

/-! ### §15c The three level pricing lemmas -/

/-- A `CCX` prices the same at every fuel, zero included — `Circ.costN?` walks constructors and
    at zero fuel `elabAt` is the identity (`FormalRV/QParam/Elab.lean`), not a failure.  That is
    what lets the three level lemmas read their `ite` arms through `Ledger.elab_ite_any` without
    pinning a fuel to the arms. -/
theorem ccx_cost_any {aenv : ArrEnv} (lenv eenv : VarEnv) (F : Nat) (a b c : GExpr) :
    (elabAt cxGadgets aenv F eenv (Circ.CCX a b c)).costN? 0 lenv aenv
      = some { t := 7, toff := 1 } := by
  cases F with
  | zero => rfl
  | succ p => rw [FormalRV.QParam.elab_CCX]; rfl

/-- **One P-level costs `n/2^s - 1` Toffolis** — `log-adder.tex:363-370`.

The two arms are different circuits on different wires and the same cost: at `s = 1` the level
reads the propagate register `B`, above it the ancilla tree `X`.  `Ledger.elab_ite_any` reads the
branch instead of deciding it, which is what makes the lemma hold at symbolic `s`.

The arms' wire expressions are obtained, not transcribed.  `Circ.costN?` prices by constructor
and never by index (§6b), so a hypothesis pinning them would claim content this proof does not
have.  The loop bound and the predicate — the two things a cost claim is about — are written out,
and `qclaPLevel_defines` pins the whole body by `rfl`. -/
theorem qclaPLevel_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qbE stE qxE sE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv sv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hsE : sE.eval eenv aenv = sv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "qclaPLevel" [nE, qbE, stE, qxE, sE] m)).costN? 0 lenv aenv
      = some (toffCost (pLevelToff nv sv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaPLevel_defines
  obtain ⟨a1, a2, a3, b1, b2, b3, hsub⟩ :
      ∃ a1 a2 a3 b1 b2 b3 : GExpr, d.body.substE (d.params.zip
        ([nE, qbE, stE, qxE, sE].map (fun e => GExpr.lit (e.eval eenv aenv))))
        = Circ.forRange "r" (.lit 1)
            (GExpr.div (.lit (nE.eval eenv aenv))
              (GExpr.pow (.lit 2) (.lit (sE.eval eenv aenv))))
            (Circ.ite (GPred.isZero (GExpr.sub (.lit (sE.eval eenv aenv)) (.lit 1)))
              (Circ.CCX a1 a2 a3) (Circ.CCX b1 b2 b3)) :=
    ⟨_, _, _, _, _, _, by rw [hparams, hbody]; rfl⟩
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, qbE, stE, qxE, sE] hm rfl hsub { t := 7, toff := 1 } (pLevelToff nv sv)
    (by simp [nexpr_eval, hnE, hsE, pLevelToff])
    (fun k => FormalRV.QParamSpec.Core.Ledger.elab_ite_any
      (Q := fun c => c.costN? 0 lenv aenv = some ({ t := 7, toff := 1 } : Cost))
      cxGadgets aenv f _ _ _ _ (ccx_cost_any lenv _ f a1 a2 a3)
      (ccx_cost_any lenv _ f b1 b2 b3))) ?_
  simp only [Option.some_inj, toffCost, Cost.mk.injEq]
  and_intros <;> omega

/-- **One G-level costs `n/2^s` Toffolis** — `log-adder.tex:372-379`.  The loop starts at
    `r = 0`, not `r = 1`: the generate tree has no missing bottom cell, and that is the whole
    difference between `n − w(n)` and `n − w(n) − ⌊log n⌋`. -/
theorem qclaGLevel_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qbE stE qzE qxE sE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv sv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hsE : sE.eval eenv aenv = sv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "qclaGLevel" [nE, qbE, stE, qzE, qxE, sE] m)).costN? 0 lenv aenv
      = some (toffCost (gLevelToff nv sv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaGLevel_defines
  obtain ⟨a1, a2, a3, b1, b2, b3, hsub⟩ :
      ∃ a1 a2 a3 b1 b2 b3 : GExpr, d.body.substE (d.params.zip
        ([nE, qbE, stE, qzE, qxE, sE].map (fun e => GExpr.lit (e.eval eenv aenv))))
        = Circ.forRange "r" (.lit 0)
            (GExpr.div (.lit (nE.eval eenv aenv))
              (GExpr.pow (.lit 2) (.lit (sE.eval eenv aenv))))
            (Circ.ite (GPred.isZero (GExpr.sub (.lit (sE.eval eenv aenv)) (.lit 1)))
              (Circ.CCX a1 a2 a3) (Circ.CCX b1 b2 b3)) :=
    ⟨_, _, _, _, _, _, by rw [hparams, hbody]; rfl⟩
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, qbE, stE, qzE, qxE, sE] hm rfl hsub { t := 7, toff := 1 } (gLevelToff nv sv)
    (by simp [nexpr_eval, hnE, hsE, gLevelToff])
    (fun k => FormalRV.QParamSpec.Core.Ledger.elab_ite_any
      (Q := fun c => c.costN? 0 lenv aenv = some ({ t := 7, toff := 1 } : Cost))
      cxGadgets aenv f _ _ _ _ (ccx_cost_any lenv _ f a1 a2 a3)
      (ccx_cost_any lenv _ f b1 b2 b3))) ?_
  simp only [Option.some_inj, toffCost, Cost.mk.injEq]
  and_intros <;> omega

/-- **One C-level costs `(n/2^s + 1)/2 - 1` Toffolis** — `log-adder.tex:381-389`.
    The bound is a ceiling written with `//`, because the grammar has no ceiling operator. -/
theorem qclaCLevel_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qbE stE qzE qxE sE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv sv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hsE : sE.eval eenv aenv = sv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "qclaCLevel" [nE, qbE, stE, qzE, qxE, sE] m)).costN? 0 lenv aenv
      = some (toffCost (cLevelToff nv sv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCLevel_defines
  obtain ⟨a1, a2, a3, b1, b2, b3, hsub⟩ :
      ∃ a1 a2 a3 b1 b2 b3 : GExpr, d.body.substE (d.params.zip
        ([nE, qbE, stE, qzE, qxE, sE].map (fun e => GExpr.lit (e.eval eenv aenv))))
        = Circ.forRange "r" (.lit 1)
            (GExpr.div (GExpr.add (GExpr.div (.lit (nE.eval eenv aenv))
                (GExpr.pow (.lit 2) (.lit (sE.eval eenv aenv)))) (.lit 1)) (.lit 2))
            (Circ.ite (GPred.isZero (.lit (sE.eval eenv aenv)))
              (Circ.CCX a1 a2 a3) (Circ.CCX b1 b2 b3)) :=
    ⟨_, _, _, _, _, _, by rw [hparams, hbody]; rfl⟩
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, qbE, stE, qzE, qxE, sE] hm rfl hsub { t := 7, toff := 1 } (cLevelToff nv sv)
    (by simp [nexpr_eval, hnE, hsE, cLevelToff])
    (fun k => FormalRV.QParamSpec.Core.Ledger.elab_ite_any
      (Q := fun c => c.costN? 0 lenv aenv = some ({ t := 7, toff := 1 } : Cost))
      cxGadgets aenv f _ _ _ _ (ccx_cost_any lenv _ f a1 a2 a3)
      (ccx_cost_any lenv _ f b1 b2 b3))) ?_
  simp only [Option.some_inj, toffCost, Cost.mk.injEq]
  and_intros <;> omega

/-! ### §15d The six round-family pricing lemmas -/

/-- A loop whose every cell is `toffCost (x k)` prices as `toffCost (Σ x k)`.  The five
    componentwise sums `cost_unrollAsc_sum` / `cost_unrollDown_sum` answer with are collapsed here,
    once, instead of in each of the six lemmas below. -/
theorem toffCost_sum (x : Nat → Nat) (N : Nat) :
    ({ t     := ∑ k ∈ Finset.range N, (toffCost (x k)).t
     , toff  := ∑ k ∈ Finset.range N, (toffCost (x k)).toff
     , cliff := ∑ k ∈ Finset.range N, (toffCost (x k)).cliff
     , rot   := ∑ k ∈ Finset.range N, (toffCost (x k)).rot
     , meas  := ∑ k ∈ Finset.range N, (toffCost (x k)).meas } : Cost)
      = toffCost (∑ k ∈ Finset.range N, x k) := by
  simp [toffCost, Finset.mul_sum]

/-- The `Inv` round families' cell: free on trip `0` (the `ite` takes `skip`), a level elsewhere. -/
def toffCellOrSkip (x : Nat → Nat) (k : Nat) : Cost := if k = 0 then {} else toffCost (x k)

/-- …and its sum, which is the same number as the forward family's, because the trip the `ite`
    throws away is the one the forward family's `1 ≤ s` never runs. -/
theorem toffCellOrSkip_sum (x : Nat → Nat) (N : Nat) :
    ({ t     := ∑ k ∈ Finset.range N, (toffCellOrSkip x k).t
     , toff  := ∑ k ∈ Finset.range N, (toffCellOrSkip x k).toff
     , cliff := ∑ k ∈ Finset.range N, (toffCellOrSkip x k).cliff
     , rot   := ∑ k ∈ Finset.range N, (toffCellOrSkip x k).rot
     , meas  := ∑ k ∈ Finset.range N, (toffCellOrSkip x k).meas } : Cost)
      = toffCost (∑ k ∈ Finset.range (N - 1), x (1 + k)) := by
  simp only [toffCellOrSkip, toffCost, Cost.mk.injEq, apply_ite Cost.t, apply_ite Cost.toff,
    apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
  refine ⟨?_, ?_, by simp, by simp, by simp⟩
  · rw [show (∑ k ∈ Finset.range N, (if k = 0 then 0 else 7 * x k))
          = ∑ k ∈ Finset.range (N - 1), 7 * x (1 + k) from sum_skip_zero (fun k => 7 * x k) N,
        Finset.mul_sum]
  · exact sum_skip_zero x N

/-- **The P-rounds cost `n − w(n) − ⌊log n⌋` Toffolis** — and this is the first three-deep
    nest in this file: `call → forRange (over `s`) → call → forRange (over `r`, trip count varying
    with the outer index) → ite → CCX`.  `Grover.cost_call_forRange_sum` is applied at a cell that
    is itself a call whose own loop rule has already been discharged; that nesting is exactly what
    §10 said was owed, and no new induction is introduced to do it. -/
theorem qclaPRounds_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 5) eenv
        (Circ.call "qclaPRounds" [nE, lgE, qbE, stE, qxE] m)).costN? 0 lenv aenv
      = some (toffCost (pRoundsToffN nv lgv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaPRounds_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "s" (.lit 1) (.lit (lgE.eval eenv aenv))
          (Circ.call "qclaPLevel"
            [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
             .lit (qxE.eval eenv aenv), .var "s"] (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 3) (("s", (GExpr.lit 1).eval eenv aenv + k) :: eenv)
        (Circ.call "qclaPLevel"
          [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
           .lit (qxE.eval eenv aenv), .var "s"] (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
        = some (toffCost (pLevelToff nv (1 + k))) := fun k =>
    qclaPLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ (.var "s")
      (MapExpr.gen (.var "#i")) rfl nv (1 + k) hnE (by simp [nexpr_eval])
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 3) hfind
    [nE, lgE, qbE, stE, qxE] hm rfl hsub (fun k => toffCost (pLevelToff nv (1 + k))) hcell
  rw [show ((GExpr.lit (lgE.eval eenv aenv)).eval eenv aenv - (GExpr.lit 1).eval eenv aenv)
        = lgv - 1 from by simp [nexpr_eval, hlgE]] at hloop
  show (elabAt cxGadgets aenv (f + 3 + 2) eenv
    (Circ.call "qclaPRounds" [nE, lgE, qbE, stE, qxE] m)).costN? 0 lenv aenv = _
  rw [hloop, toffCost_sum]
  rfl

/-- **The G-rounds cost `n − w(n)` Toffolis.**  The loop is `1 ≤ s < lg + 1` — one more
    round than the P-rounds, and its levels start at `r = 0` rather than `r = 1`.  Those two
    differences together are the whole `⌊log n⌋`. -/
theorem qclaGRounds_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 5) eenv
        (Circ.call "qclaGRounds" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (toffCost (gRoundsToffN nv lgv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaGRounds_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "s" (.lit 1) (GExpr.add (.lit (lgE.eval eenv aenv)) (.lit 1))
          (Circ.call "qclaGLevel"
            [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
             .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 3) (("s", (GExpr.lit 1).eval eenv aenv + k) :: eenv)
        (Circ.call "qclaGLevel"
          [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
           .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
        = some (toffCost (gLevelToff nv (1 + k))) := fun k =>
    qclaGLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _ (.var "s")
      (MapExpr.gen (.var "#i")) rfl nv (1 + k) hnE (by simp [nexpr_eval])
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 3) hfind
    [nE, lgE, qbE, stE, qzE, qxE] hm rfl hsub (fun k => toffCost (gLevelToff nv (1 + k))) hcell
  rw [show ((GExpr.add (GExpr.lit (lgE.eval eenv aenv)) (GExpr.lit 1)).eval eenv aenv
              - (GExpr.lit 1).eval eenv aenv) = lgv from by simp [nexpr_eval, hlgE]] at hloop
  show (elabAt cxGadgets aenv (f + 3 + 2) eenv
    (Circ.call "qclaGRounds" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [hloop, toffCost_sum]
  rfl

/-- **The C-rounds-inverse cost** — the ascending spelling of the C family, `0 ≤ s < lg`. -/
theorem qclaCRoundsInv_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 5) eenv
        (Circ.call "qclaCRoundsInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (toffCost (cRoundsToffN nv lgv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCRoundsInv_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "s" (.lit 0) (.lit (lgE.eval eenv aenv))
          (Circ.call "qclaCLevel"
            [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
             .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 3) (("s", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
        (Circ.call "qclaCLevel"
          [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
           .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
        = some (toffCost (cLevelToff nv k)) := fun k =>
    qclaCLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _ (.var "s")
      (MapExpr.gen (.var "#i")) rfl nv k hnE (by simp [nexpr_eval])
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 3) hfind
    [nE, lgE, qbE, stE, qzE, qxE] hm rfl hsub (fun k => toffCost (cLevelToff nv k)) hcell
  rw [show ((GExpr.lit (lgE.eval eenv aenv)).eval eenv aenv - (GExpr.lit 0).eval eenv aenv)
        = lgv from by simp [nexpr_eval, hlgE]] at hloop
  show (elabAt cxGadgets aenv (f + 3 + 2) eenv
    (Circ.call "qclaCRoundsInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [hloop, toffCost_sum]
  rfl

/-- **The C-rounds, descending** — `for lg > s ≥ 0`.  `Grover.cost_call_forRange_sum` does
    not apply: `forRangeDown` has no lower bound and its fold moves the seed (`downFrom_succ` in
    `FormalRV/QParam/Elab.lean`), so the descent is written out and closed by
    `Grover.cost_unrollDown_sum`, as §14d does. -/
theorem qclaCRounds_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 5) eenv
        (Circ.call "qclaCRounds" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (toffCost (cRoundsToffN nv lgv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCRounds_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRangeDown "s" (.lit (lgE.eval eenv aenv))
          (Circ.call "qclaCLevel"
            [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
             .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 3) (("s", k) :: eenv)
        (Circ.call "qclaCLevel"
          [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
           .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
        = some (toffCost (cLevelToff nv k)) := fun k =>
    qclaCLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _ (.var "s")
      (MapExpr.gen (.var "#i")) rfl nv k hnE (by simp [nexpr_eval])
  show (elabAt cxGadgets aenv (f + 4 + 1) eenv
    (Circ.call "qclaCRounds" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 4) eenv hfind
        [nE, lgE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_forRangeDown,
      show (GExpr.lit (lgE.eval eenv aenv)).eval eenv aenv = lgv from by simp [nexpr_eval, hlgE],
      FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollDown_sum lenv aenv 0
        (fun k => toffCost (cLevelToff nv k)) hcell lgv,
      toffCost_sum]
  rfl

/-- **The P-rounds inverse** — descending and skipping trip `0`, so the cell family is
    `if s = 0 then skip else one P-level`.  Its total is the same `n − w(n) − ⌊log n⌋`. -/
theorem qclaPRoundsInv_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 6) eenv
        (Circ.call "qclaPRoundsInv" [nE, lgE, qbE, stE, qxE] m)).costN? 0 lenv aenv
      = some (toffCost (pRoundsToffN nv lgv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaPRoundsInv_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRangeDown "s" (.lit (lgE.eval eenv aenv))
          (Circ.ite (GPred.nonzero (.var "s"))
            (Circ.call "qclaPLevel"
              [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
               .lit (qxE.eval eenv aenv), .var "s"] (MapExpr.gen (.var "#i")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 4) (("s", k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "s"))
          (Circ.call "qclaPLevel"
            [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
             .lit (qxE.eval eenv aenv), .var "s"] (MapExpr.gen (.var "#i")))
          Circ.skip)).costN? 0 lenv aenv
        = some (toffCellOrSkip (pLevelToff nv) k) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have hp : (GPred.nonzero (GExpr.var "s")).eval (("s", (0 : Nat)) :: eenv) aenv = false := by
        simp [GPred.eval, nexpr_eval]
      rw [show f + 4 = f + 3 + 1 from rfl,
          FormalRV.QParam.elab_ite_false cxGadgets aenv (f + 3) _ hp,
          FormalRV.QParam.elab_skip, toffCellOrSkip, ite_eq_left rfl]
      rfl
    · have hp : (GPred.nonzero (GExpr.var "s")).eval (("s", k) :: eenv) aenv = true := by
        simp [GPred.eval, nexpr_eval, hk]
      rw [show f + 4 = f + 3 + 1 from rfl,
          FormalRV.QParam.elab_ite_true cxGadgets aenv (f + 3) _ hp,
          toffCellOrSkip, ite_eq_right hk]
      exact qclaPLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ (.var "s")
        (MapExpr.gen (.var "#i")) rfl nv k hnE (by simp [nexpr_eval])
  show (elabAt cxGadgets aenv (f + 5 + 1) eenv
    (Circ.call "qclaPRoundsInv" [nE, lgE, qbE, stE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 5) eenv hfind
        [nE, lgE, qbE, stE, qxE] hm, hsub,
      show f + 5 = f + 4 + 1 from rfl, FormalRV.QParam.elab_forRangeDown,
      show (GExpr.lit (lgE.eval eenv aenv)).eval eenv aenv = lgv from by simp [nexpr_eval, hlgE],
      FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollDown_sum lenv aenv 0
        (toffCellOrSkip (pLevelToff nv)) hcell lgv,
      toffCellOrSkip_sum]
  rfl

/-- **The G-rounds inverse** — the same shape one round taller. -/
theorem qclaGRoundsInv_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 6) eenv
        (Circ.call "qclaGRoundsInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (toffCost (gRoundsToffN nv lgv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaGRoundsInv_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRangeDown "s" (GExpr.add (.lit (lgE.eval eenv aenv)) (.lit 1))
          (Circ.ite (GPred.nonzero (.var "s"))
            (Circ.call "qclaGLevel"
              [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
               .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
              (MapExpr.gen (.var "#i")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 4) (("s", k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "s"))
          (Circ.call "qclaGLevel"
            [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
             .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
            (MapExpr.gen (.var "#i")))
          Circ.skip)).costN? 0 lenv aenv
        = some (toffCellOrSkip (gLevelToff nv) k) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have hp : (GPred.nonzero (GExpr.var "s")).eval (("s", (0 : Nat)) :: eenv) aenv = false := by
        simp [GPred.eval, nexpr_eval]
      rw [show f + 4 = f + 3 + 1 from rfl,
          FormalRV.QParam.elab_ite_false cxGadgets aenv (f + 3) _ hp,
          FormalRV.QParam.elab_skip, toffCellOrSkip, ite_eq_left rfl]
      rfl
    · have hp : (GPred.nonzero (GExpr.var "s")).eval (("s", k) :: eenv) aenv = true := by
        simp [GPred.eval, nexpr_eval, hk]
      rw [show f + 4 = f + 3 + 1 from rfl,
          FormalRV.QParam.elab_ite_true cxGadgets aenv (f + 3) _ hp,
          toffCellOrSkip, ite_eq_right hk]
      exact qclaGLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _ (.var "s")
        (MapExpr.gen (.var "#i")) rfl nv k hnE (by simp [nexpr_eval])
  show (elabAt cxGadgets aenv (f + 5 + 1) eenv
    (Circ.call "qclaGRoundsInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 5) eenv hfind
        [nE, lgE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 5 = f + 4 + 1 from rfl, FormalRV.QParam.elab_forRangeDown,
      show (GExpr.add (GExpr.lit (lgE.eval eenv aenv)) (GExpr.lit 1)).eval eenv aenv = lgv + 1
        from by simp [nexpr_eval, hlgE],
      FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollDown_sum lenv aenv 0
        (toffCellOrSkip (gLevelToff nv)) hcell (lgv + 1),
      toffCellOrSkip_sum, Nat.add_sub_cancel]
  rfl

/-! ### §15e The carry tree itself -/

/-- **`qclaCarry` costs `2·pToff + gToff + cToff` Toffolis** — Draper's four round families
    in order, `Grover.cost_seq` three times.  The body is right-nested `seq`, so the four calls
    elaborate at fuels `f+8`, `f+7`, `f+6`, `f+6`; each of the four lemmas above is stated at
    polymorphic fuel, which is why one statement covers every position. -/
theorem qclaCarry_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 10) eenv
        (Circ.call "qclaCarry" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (carryCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCarry_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaPRounds"
            [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
             .lit (stE.eval eenv aenv), .lit (qxE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaGRounds"
              [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
               .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "qclaCRounds"
                [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
                 .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
                (MapExpr.gen (.var "#i")))
              (Circ.call "qclaPRoundsInv"
                [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
                 .lit (stE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
                (MapExpr.gen (.var "#i"))))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 9 + 1) eenv
    (Circ.call "qclaCarry" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 9) eenv hfind
        [nE, lgE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaPRounds_elab_cost (aenv := aenv) eenv lenv (f + 3) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaGRounds_elab_cost (aenv := aenv) eenv lenv (f + 2) _ _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (qclaCRounds_elab_cost (aenv := aenv) eenv lenv (f + 1) _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
        (qclaPRoundsInv_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)))) ?_
  simp only [Option.some_inj, carryCost, toffCost, carryToffN,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- **`qclaCarryInv` costs the same vector** — P, C⁻¹, G⁻¹, P⁻¹.  It is not the same
    circuit and the two columns are not interchangeable: `cxCarryInvReq` is a different parsed
    block, proved separately, and the round families appear in a different order. -/
theorem qclaCarryInv_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 10) eenv
        (Circ.call "qclaCarryInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (carryCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCarryInv_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaPRounds"
            [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
             .lit (stE.eval eenv aenv), .lit (qxE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaCRoundsInv"
              [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
               .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "qclaGRoundsInv"
                [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
                 .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
                (MapExpr.gen (.var "#i")))
              (Circ.call "qclaPRoundsInv"
                [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
                 .lit (stE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
                (MapExpr.gen (.var "#i"))))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 9 + 1) eenv
    (Circ.call "qclaCarryInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 9) eenv hfind
        [nE, lgE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaPRounds_elab_cost (aenv := aenv) eenv lenv (f + 3) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaCRoundsInv_elab_cost (aenv := aenv) eenv lenv (f + 2) _ _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (qclaGRoundsInv_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
        (qclaPRoundsInv_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)))) ?_
  simp only [Option.some_inj, carryCost, toffCost, carryToffN,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-! ### §15f The `define` chain — `wgt` / `pToff` / `gToff` / `cToff` / `carryToff`

This is blocker (a).  The `.prog` writes Draper's counts in the closed form
`pToff(n,lg) = n − wgt(n) − ilog2(n)` with `wgt(n) = popCount(n, n)`, while the circuit produces a
Σ of shifts.  `BasisRail` §8b″ supplies the two halves the tree was missing — `popCount n n` is
`binWeight n`, and the three round sums in additive form — and this section spends them inside
`SExpr.evalF`.  `evalF` lands in ℂ and `toN` is noncomputable, so none of this is `#eval`able;
it is symbolic throughout. -/

theorem wgt_lookup :
    cxDefs.find? (fun p => p.1 == "wgt")
      = some ("wgt", { params := ["n"], body := SExpr.app "popCount" [.var "n", .var "n"] }) := rfl

theorem pToff_lookup :
    cxDefs.find? (fun p => p.1 == "pToff")
      = some ("pToff", ⟨["n", "lg"], [],
          SExpr.sub (SExpr.sub (.var "n") (SExpr.app "wgt" [.var "n"]))
                    (SExpr.ilog2 (.var "n"))⟩) := rfl

theorem gToff_lookup :
    cxDefs.find? (fun p => p.1 == "gToff")
      = some ("gToff", ⟨["n", "lg"], [],
          SExpr.sub (.var "n") (SExpr.app "wgt" [.var "n"])⟩) := rfl

theorem cToff_lookup :
    cxDefs.find? (fun p => p.1 == "cToff")
      = some ("cToff", ⟨["n", "lg"], [],
          SExpr.sub (SExpr.sub (.var "n") (SExpr.ilog2 (.var "n"))) (.lit 1)⟩) := rfl

theorem carryToff_lookup :
    cxDefs.find? (fun p => p.1 == "carryToff")
      = some ("carryToff", ⟨["n", "lg"], [],
          SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "pToff" [.var "n", .var "lg"]))
                       (SExpr.app "gToff" [.var "n", .var "lg"]))
            (SExpr.app "cToff" [.var "n", .var "lg"])⟩) := rfl

/-- `QParamEval.evalF_app_any` at a two-parameter `define`, with the callee context in cons form.
    The one-parameter companion is §12a's `evalF_app1_unfold`; neither is a second unfolding
    rule. -/
theorem evalF_app2_unfold (nm p q : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun r => r.1 == nm) = some (nm, { params := [p, q], body := bd }))
    (F : Nat) (c : Ctx) (A B : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B] _ hlk]; rfl

private theorem look_n1 (c : Ctx) (v : ℂ) :
    ({ c with vars := ("n", v) :: c.vars } : Ctx).lookupVar "n" = v := by simp [Ctx.lookupVar]

private theorem look_n2 (c : Ctx) (v w : ℂ) :
    ({ c with vars := ("n", v) :: ("lg", w) :: c.vars } : Ctx).lookupVar "n" = v := by
  simp [Ctx.lookupVar]

/-- **`wgt(n)` reads as `binWeight n`** — the bridge, inside `evalF`.  `popCount(n, n)`
    is the only popcount the grammar can express, and `BasisRail.wgt_eq_binWeight` is what says it
    is Draper's `w`. -/
theorem wgt_value (F : Nat) (c : Ctx) (nv : Nat) (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "wgt" [.var "n"]) = ((binWeight nv : ℕ) : ℂ) := by
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app1_unfold "wgt" "n" _ wgt_lookup (F + 2) c (.var "n"),
      evalF_var_any, hn,
      popCount_app_value F { c with vars := ("n", ((nv : ℕ) : ℂ)) :: c.vars }
        (.var "n") (.var "n") nv nv
        (by rw [evalF_var_any, look_n1]) (by rw [evalF_var_any, look_n1]),
      wgt_eq_binWeight]

/-- **`pToff(n, lg)` reads as the P-rounds' own Σ.**  The `requires 2^lg ≤ n < 2·2^lg`
    is what makes `ilog2 n` read as `lg` (`BasisRail.log_eq_of_pow_le`) — the gadget's `lg`
    parameter is not an independent quantity. -/
theorem pToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "pToff" [.var "n", .var "lg"])
      = ((pRoundsToffN nv lgv : ℕ) : ℂ) := by
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app2_unfold "pToff" "n" "lg" _ pToff_lookup (F + 4) c (.var "n") (.var "lg")]
  simp only [evalF_var_any, hn, hlg]
  rw [evalF_sub_any, evalF_sub_any, evalF_var_any, look_n2,
      show F + 4 = (F + 1) + 3 from rfl, wgt_value (F + 1) _ nv (look_n2 c _ _),
      evalF_ilog2_any, evalF_var_any, look_n2, toN_natCast, log_eq_of_pow_le nv lgv hlo hhi]
  have h := pRounds_add nv lgv hlo hhi
  have hc : ((pRoundsToffN nv lgv : ℕ) : ℂ) + ((binWeight nv : ℕ) : ℂ) + ((lgv : ℕ) : ℂ)
      = ((nv : ℕ) : ℂ) := by exact_mod_cast congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) h
  rw [← hc]; ring

/-- **`gToff(n, lg)` reads as the G-rounds' own Σ.** -/
theorem gToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "gToff" [.var "n", .var "lg"])
      = ((gRoundsToffN nv lgv : ℕ) : ℂ) := by
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app2_unfold "gToff" "n" "lg" _ gToff_lookup (F + 3) c (.var "n") (.var "lg")]
  simp only [evalF_var_any, hn, hlg]
  rw [evalF_sub_any, evalF_var_any, look_n2, wgt_value F _ nv (look_n2 c _ _)]
  have h := gRounds_add nv lgv hlo hhi
  have hc : ((gRoundsToffN nv lgv : ℕ) : ℂ) + ((binWeight nv : ℕ) : ℂ) = ((nv : ℕ) : ℂ) := by
    exact_mod_cast congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) h
  rw [← hc]; ring

/-- **`cToff(n, lg)` reads as the C-rounds' own Σ.**  Weight-free — the shift half and
    the ceiling half cancel it (`BasisRail.draperCSum`), which is why this line has no `wgt`. -/
theorem cToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "cToff" [.var "n", .var "lg"])
      = ((cRoundsToffN nv lgv : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "cToff" "n" "lg" _ cToff_lookup F c (.var "n") (.var "lg")]
  simp only [evalF_var_any, hn, hlg]
  rw [evalF_sub_any, evalF_sub_any, evalF_var_any, look_n2, evalF_ilog2_any, evalF_var_any,
      look_n2, toN_natCast, log_eq_of_pow_le nv lgv hlo hhi, evalF_lit_any]
  have h := cRounds_add nv lgv hlo hhi
  have hc : ((cRoundsToffN nv lgv : ℕ) : ℂ) + ((lgv : ℕ) : ℂ) + ((1 : ℕ) : ℂ)
      = ((nv : ℕ) : ℂ) := by exact_mod_cast congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) h
  rw [← hc]; push_cast; ring

/-- **`carryToff(n, lg)` reads as the circuit's own Toffoli count.**  This is the equation
    the whole column turns on: `2·P + G + C`, each side computed independently — the left from the
    paper's closed forms through `evalF`, the right from four `Circ` loops through `costN?`. -/
theorem carryToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 6) c (SExpr.app "carryToff" [.var "n", .var "lg"])
      = ((carryToffN nv lgv : ℕ) : ℂ) := by
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app2_unfold "carryToff" "n" "lg" _ carryToff_lookup (F + 5) c (.var "n") (.var "lg")]
  simp only [evalF_var_any, hn, hlg]
  rw [evalF_add_any, evalF_add_any, evalF_mul_any, evalF_lit_any,
      pToff_value F _ nv lgv (look_n2 c _ _) (by simp [Ctx.lookupVar]) hlo hhi,
      show F + 5 = (F + 1) + 4 from rfl,
      gToff_value (F + 1) _ nv lgv (look_n2 c _ _) (by simp [Ctx.lookupVar]) hlo hhi,
      show F + 1 + 4 = (F + 4) + 1 from rfl,
      cToff_value (F + 4) _ nv lgv (look_n2 c _ _) (by simp [Ctx.lookupVar]) hlo hhi,
      carryToffN]
  push_cast; ring

/-! ### §15g The context and the spec halves -/

/-- Bound to `n` and `lg`, the two names the carry line mentions. -/
noncomputable def cxCtxNL (dim n lg : Nat) : Ctx :=
  ctxOf cxTopReq dim [("n", n), ("lg", lg)]

theorem cxCtxNL_vars (dim n lg : Nat) :
    (cxCtxNL dim n lg).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ)), ("lg", ((lg : ℕ) : ℂ)) ] := rfl

theorem look_nNL (dim n lg : Nat) : (cxCtxNL dim n lg).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxNL_vars]

theorem look_lgNL (dim n lg : Nat) : (cxCtxNL dim n lg).lookupVar "lg" = ((lg : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxNL_vars]

/-- The `resource` line's `carryToff(n, lg)`, at the block's own fuel `64 = 58 + 6`. -/
theorem carryToff_at_ctx (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.app "carryToff" [.var "n", .var "lg"])
      = ((carryToffN n lg : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 58 + 6 from rfl]
  exact carryToff_value 58 (cxCtxNL dim n lg) n lg (look_nNL dim n lg) (look_lgNL dim n lg) hlo hhi

theorem qclaCarry_resource_is_the_parse :
    cxCarryReq.resource =
      [ (ResKey.toffoli, .app "carryToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "carryToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .lit 0), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .app "carryToff" [.var "n", .var "lg"]) ] := rfl

theorem qclaCarryInv_resource_is_the_parse :
    cxCarryInvReq.resource =
      [ (ResKey.toffoli, .app "carryToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "carryToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .lit 0), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .app "carryToff" [.var "n", .var "lg"]) ] := rfl

theorem qclaCarry_R_count_parsed (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    specCostOK cxCarryReq cxDefs 64 (cxCtxNL dim n lg) (carryCost n lg) := by
  intro key val hmem
  rw [qclaCarry_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := carryToffN n lg) (carryToff_at_ctx dim n lg hlo hhi)
  · refine toI_of_natCast_eq (m := 7 * carryToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, carryToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ops : not constrained by `specCostOK`

theorem qclaCarryInv_R_count_parsed (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    specCostOK cxCarryInvReq cxDefs 64 (cxCtxNL dim n lg) (carryCost n lg) := by
  intro key val hmem
  rw [qclaCarryInv_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := carryToffN n lg) (carryToff_at_ctx dim n lg hlo hhi)
  · refine toI_of_natCast_eq (m := 7 * carryToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, carryToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

/-! ### §15h The columns, welded -/

theorem qclaCarry_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 10) env
        (Circ.call "qclaCarry" [nE, lgE, qbE, stE, qzE, qxE] m))
      cxCarryReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaCarry_elab_cost env env off nE lgE qbE stE qzE qxE m hm n lg hnE hlgE)
    (qclaCarry_R_count_parsed dim n lg hlo hhi)

theorem qclaCarryInv_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 10) env
        (Circ.call "qclaCarryInv" [nE, lgE, qbE, stE, qzE, qxE] m))
      cxCarryInvReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaCarryInv_elab_cost env env off nE lgE qbE stE qzE qxE m hm n lg hnE hlgE)
    (qclaCarryInv_R_count_parsed dim n lg hlo hhi)

/-! ### §15i Anti-vacuity and the controls

`qclaCarry`'s `requires` is `0 < n ∧ 0 < st ∧ 2^lg ≤ n ∧ n < 2·2^lg ∧ (disjointness) ∧
qb + st*n ≤ dim ∧ qz + n + 1 ≤ dim ∧ qx + n ≤ dim`.  At `n = 5`, `lg = 2`, `st = 1`, `qb = 0`,
`qz = 8`, `qx = 20`, `dim = 64`: `0 < 5` ✓, `0 < 1` ✓, `4 ≤ 5 < 8` ✓, the three bands
`{0..4}`, `{9..13}`, `{20..24}` are pairwise disjoint ✓, `5 ≤ 64`, `14 ≤ 64`, `25 ≤ 64` ✓.
`n = 5` is not a power of two, so `w(5) = 2` and `⌊log 5⌋ = 2` are different numbers and the
column is not reachable by a degenerate reading: `P = 5 − 2 − 2 = 1`, `G = 5 − 2 = 3`,
`C = 5 − 2 − 1 = 2`, total `2·1 + 3 + 2 = 7`. -/

theorem qclaCarry_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 10) [("n", 5), ("lg", 2)]
        (Circ.call "qclaCarry" [.var "n", .var "lg", .lit 0, .lit 1, .lit 8, .lit 20]
          MapExpr.idM))
      cxCarryReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaCarry_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") (.lit 0) (.lit 1) (.lit 8) (.lit 20) MapExpr.idM rfl rfl rfl
    (by norm_num) (by norm_num)

theorem qclaCarryInv_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 10) [("n", 5), ("lg", 2)]
        (Circ.call "qclaCarryInv" [.var "n", .var "lg", .lit 0, .lit 1, .lit 8, .lit 20]
          MapExpr.idM))
      cxCarryInvReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaCarryInv_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") (.lit 0) (.lit 1) (.lit 8) (.lit 20) MapExpr.idM rfl rfl rfl
    (by norm_num) (by norm_num)

/-- …and the three round families really are three different numbers at that width, so the
    composite is not `4·P` in disguise. -/
theorem carry_sums_at_five_two :
    pRoundsToffN 5 2 = 1 ∧ gRoundsToffN 5 2 = 3 ∧ cRoundsToffN 5 2 = 2 ∧ carryToffN 5 2 = 7 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem qclaCarry_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "qclaCarry" [.var "n", .var "lg", .lit 0, .lit 1, .lit 8, .lit 20]
          MapExpr.idM)) = none := rfl

/-- The fuel control.  At seven peels the four round calls are inlined but their level calls are
    not, so `Circ.costN?` meets an un-priced `.call` and refuses outright — `none`, not a wrong
    number.  That is the healthy failure mode; §13's and §14's traps are the other one. -/
theorem qclaCarry_at_seven_peels_refuses :
    Circ.cost? [] []
      (elabAt cxGadgets [] 7 []
        (Circ.call "qclaCarry" [.lit 5, .lit 2, .lit 0, .lit 1, .lit 8, .lit 20] MapExpr.idM))
      = none := rfl

theorem qclaCarry_at_ten_peels_reads_seven_toffolis :
    Circ.cost? [] []
      (elabAt cxGadgets [] 10 []
        (Circ.call "qclaCarry" [.lit 5, .lit 2, .lit 0, .lit 1, .lit 8, .lit 20] MapExpr.idM))
      = some { t := 49, toff := 7 } := rfl

end FormalRV.Audit.CainXu2026.ResourceProof
