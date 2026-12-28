import FormalRV.Audit.Zhou2025.Semantic.Bindings.Source
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.TopColumn
import FormalRV.Audit.Zhou2025.Semantic.Composition.Lower
import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.MultiplicationColumn
import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.TopColumn

/-!
# The Toffoli count of the authored Zhou et al. 2025 program

`Zhou2025.prog`'s driver `zhRecycled` prepares the two runway registers, then for each exponent
window runs GE2021's two-pass runway multiplication and reads the window out semiclassically. This
module prices the parsed call `zhRecycled(cb)` at every parameter point, using GE2021's existing
pricing lemmas for every imported gadget (transported by `zhou_arithmetic_elab`), and evaluates its
Toffoli field at Zhou et al.'s Table II point.

What is proved: the elaborated source prices to `zhCost` (`zhRecycled_elab_cost`); its Toffoli
field is `2·toffPrep + numMults · 2·(numWinMul · toffLookupAdd + foldPair)`, the source's own
`define`s (`zhCost_toff`); and at `bits = 2048`, `w_exp = 3`, `w_mul = 4`, `gSep = 96`, `cm = 43`,
`n_e = 3029` it is `6,902,206,416` (`zhou_toffoli_at_table_two`). That is a count of the source's
Toffoli gates as written. It is not a count of the paper's transversal implementation, of magic
states consumed by a schedule, or a physical estimate. No `sorry`, no `axiom`, no `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace FormalRV.Audit.Zhou2025.ResourceCount

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.Zhou2025.Driver (zWidth)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (hadamardsCost toffLookupAddN cosetPrepLowCost)
open GERunway
open FormalRV.Audit.Zhou2025.Semantic
open CxGenvCongr (callNames)

/-! ## The driver, as the file writes it -/

/- The size of window `m`, `min(wExp, nA + ehL - m*wExp)`, is `Driver.zWidth`. -/

/-- The record slot of bit `i` of window `m`. -/
def slotE (cbE : GExpr) : GExpr :=
  .add (.add (.add cbE (.var "readBase")) (.mul (.var "m") (.var "wExp"))) (.var "i")

/-- One semiclassical readout cell: the phase ladder, `H`, the measurement and the reset. -/
def cellBody (cbE : GExpr) : Circ :=
  Circ.seq
    (Circ.forRange "d" (.lit 1)
      (.add (.mod (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "nA")) (.lit 1))
      (Circ.cif (.sub (slotE cbE) (.var "d"))
        (Circ.Rz (.add (.var "expWire") (.var "i")) (.var "d"))))
    (Circ.seq (Circ.H (.add (.var "expWire") (.var "i")))
      (Circ.seq (Circ.measure (.add (.var "expWire") (.var "i")) (slotE cbE))
        (Circ.cif (slotE cbE) (Circ.X (.add (.var "expWire") (.var "i"))))))

/-- One exponent window: Hadamards, the two-pass multiplication, the readout cells. -/
def windowBody (cbE : GExpr) : Circ :=
  Circ.seq (Circ.call "hadamards" [.var "expWire", zWidth] (MapExpr.gen (.var "#i")))
    (Circ.seq
      (Circ.call "gMultiplicationRwLoaded"
        [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
         .var "pBase", .var "wBase", .var "outBase", .var "addrZone", .var "expWire", .lit 0,
         .var "m", .var "numWin", .var "numWinMul", .var "tSize", .var "ctrl",
         .add cbE (.mul (.var "m") (.var "windowRecords"))]
        (MapExpr.gen (.var "#i")))
      (Circ.forRange "i" (.lit 0) zWidth (cellBody cbE)))

def zhBody (cbE : GExpr) : Circ :=
  Circ.seq
    (Circ.call "gePrepareRunways"
      [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1, .var "gSep", .var "pBase",
       .var "outBase", .var "addBase"] (MapExpr.gen (.var "#i")))
    (Circ.seq
      (Circ.call "gePrepareRunways"
        [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0, .var "gSep", .var "wBase",
         .var "outBase", .var "addBase"] (MapExpr.gen (.var "#i")))
      (Circ.seq (Circ.X (.var "ctrl"))
        (Circ.forRange "m" (.lit 0) (.var "numMults") (windowBody cbE))))

/-- The parsed driver is `zhBody` over its one formal: a pin, so an edit of the file moves it. -/
theorem zhRecycled_defines :
    ∃ d : GadgetDef, GadgetEnv.find zhGadgets "zhRecycled" = some d
      ∧ d.params = ["cb"] ∧ d.body = zhBody (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- After the call is inlined, the body calls only imported GE2021 gadgets. -/
theorem zhBody_calls_imported (cbv : Nat) :
    ∀ name ∈ callNames (zhBody (.lit cbv)), name ∈ importedArithmeticNames := by
  rw [show callNames (zhBody (.lit cbv)) = callNames (zhBody (.lit 0)) from rfl]
  decide

/-! ## Costs -/

/-- The phase ladder of a cell with `L` rotations: `Rz(·, d)` for `d = 1, …, L`. -/
def ladderCost (L : Nat) : Cost :=
  { t := ∑ k ∈ Finset.range L, (rzCost (1 + k)).t
    toff := ∑ k ∈ Finset.range L, (rzCost (1 + k)).toff
    cliff := ∑ k ∈ Finset.range L, (rzCost (1 + k)).cliff
    rot := ∑ k ∈ Finset.range L, (rzCost (1 + k)).rot
    meas := ∑ k ∈ Finset.range L, (rzCost (1 + k)).meas }

def cellCost (L : Nat) : Cost :=
  ladderCost L + ({ cliff := 1 } + ({ meas := 1 } + { cliff := 1 }))

/-- The cells of window `m`, with `L = (m·wExp + i) mod nA` rotations each. -/
def cellsCost (we nA nE m : Nat) : Cost :=
  { t := ∑ i ∈ Finset.range (min we (nE - m * we)), (cellCost ((m * we + i) % nA)).t
    toff := ∑ i ∈ Finset.range (min we (nE - m * we)), (cellCost ((m * we + i) % nA)).toff
    cliff := ∑ i ∈ Finset.range (min we (nE - m * we)), (cellCost ((m * we + i) % nA)).cliff
    rot := ∑ i ∈ Finset.range (min we (nE - m * we)), (cellCost ((m * we + i) % nA)).rot
    meas := ∑ i ∈ Finset.range (min we (nE - m * we)), (cellCost ((m * we + i) % nA)).meas }

def windowCost (v : String → Nat) (tT : Nat → Nat) (m : Nat) : Cost :=
  hadamardsCost (min (v "wExp") (v "nA" + v "ehL" - m * v "wExp")) +
    (mulRwCost (v "wExp") (v "wMul") (v "W") (v "bits") (v "gSep") (v "pieceLen") m
        (v "numWinMul") (v "tSize") tT +
      cellsCost (v "wExp") (v "nA") (v "nA" + v "ehL") m)

def windowsCost (v : String → Nat) (tT : Nat → Nat) : Cost :=
  { t := ∑ m ∈ Finset.range (v "numMults"), (windowCost v tT m).t
    toff := ∑ m ∈ Finset.range (v "numMults"), (windowCost v tT m).toff
    cliff := ∑ m ∈ Finset.range (v "numMults"), (windowCost v tT m).cliff
    rot := ∑ m ∈ Finset.range (v "numMults"), (windowCost v tT m).rot
    meas := ∑ m ∈ Finset.range (v "numMults"), (windowCost v tT m).meas }

def zhCost (v : String → Nat) (tT : Nat → Nat) : Cost :=
  prepRwCost (v "bits") (v "cm") (v "N") (v "Ninv") 1 (v "gSep") +
    (prepRwCost (v "bits") (v "cm") (v "N") (v "Ninv") 0 (v "gSep") +
      ({ cliff := 1 } + windowsCost v tT))

/-! ## Variables under loop binders -/

/-- A loop binder other than `s` does not change `s`'s value. -/
private theorem var_under (b s : String) (x : Nat) (e : VarEnv) (aenv : ArrEnv) (h : b ≠ s) :
    (GExpr.var s).eval ((b, x) :: e) aenv = (GExpr.var s).eval e aenv := by
  have hb : (b == s) = false := by simp [h]
  simp [GExpr.eval_var, List.find?, hb]

/-- A loop binder reads its own value. -/
private theorem var_self (b : String) (x : Nat) (e : VarEnv) (aenv : ArrEnv) :
    (GExpr.var b).eval ((b, x) :: e) aenv = x := by
  simp [GExpr.eval_var, List.find?]

/-! ## Pricing -/

set_option maxHeartbeats 2000000 in
/-- A readout cell with `L` ladder rotations prices to `cellCost L`. -/
theorem cell_elab_cost (f : Nat) (env lenv : VarEnv) (aenv : ArrEnv) (cbE : GExpr) (L : Nat)
    (hL : (GExpr.add (.mod (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "nA"))
        (.lit 1)).eval env aenv - (GExpr.lit 1).eval env aenv = L) :
    (elabAt ResourceProof.geGadgets aenv (f + 5) env (cellBody cbE)).costN? 0 lenv aenv = some (cellCost L) := by
  rw [show f + 5 = (f + 4) + 1 from rfl, cellBody, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [show f + 4 = (f + 3) + 1 from rfl, FormalRV.QParam.elab_forRange, hL]
    refine FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
      (fun k => rzCost (1 + k)) (fun k => ?_) L
    rw [show f + 3 = (f + 2) + 1 from rfl, FormalRV.QParam.elab_cif,
      show f + 2 = (f + 1) + 1 from rfl, FormalRV.QParam.elab_Rz]
    simp only [Circ.costN?, beq_self_eq_true, ite_true, GExpr.eval_lit, var_self]
  · rw [show f + 4 = (f + 3) + 1 from rfl, FormalRV.QParam.elab_seq]
    refine cost_seq (by rw [show f + 3 = (f + 2) + 1 from rfl, FormalRV.QParam.elab_H]; rfl) ?_
    rw [show f + 3 = (f + 2) + 1 from rfl, FormalRV.QParam.elab_seq]
    refine cost_seq (by rw [show f + 2 = (f + 1) + 1 from rfl, FormalRV.QParam.elab_measure]; rfl) ?_
    rw [show f + 2 = (f + 1) + 1 from rfl, FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    rfl

set_option maxHeartbeats 4000000 in
/-- Window `k` (the binder `m = k`) prices to `windowCost v tT k`. -/
theorem window_elab_cost (f : Nat) (env lenv : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (tT : Nat → Nat) (cbE : GExpr) (k : Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hw2 : 2 ≤ v "wExp" + v "wMul") :
    (elabAt ResourceProof.geGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 33) (("m", 0 + k) :: env)
        (windowBody cbE)).costN? 0 lenv aenv = some (windowCost v tT k) := by
  set E : VarEnv := ("m", 0 + k) :: env with hE
  have ev : ∀ s, "m" ≠ s → s ≠ "dim" → (GExpr.var s).eval E aenv = v s :=
    fun s hs hd => by rw [hE, var_under "m" s _ env aenv hs]; exact hargs s hd
  have evm : (GExpr.var "m").eval E aenv = k := by rw [hE, var_self]; omega
  have hwin : zWidth.eval E aenv = min (v "wExp") (v "nA" + v "ehL" - k * v "wExp") := by
    simp only [zWidth, GExpr.eval_ifLt, GExpr.eval_sub, GExpr.eval_add, GExpr.eval_mul]
    simp only [ev "wExp" (by decide) (by decide), ev "nA" (by decide) (by decide),
      ev "ehL" (by decide) (by decide), evm]
    exact (min_def_lt _ _).symm
  set W6 := 6 * (v "wExp" + v "wMul") with hW6
  rw [show f + W6 + 33 = (f + W6 + 32) + 1 by omega, windowBody, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · rw [show f + W6 + 32 = (f + W6 + 29) + 3 by omega]
    exact ResourceProof.hadamards_elab_cost E lenv _ _ _ (MapExpr.gen (.var "#i")) rfl _ hwin
  · rw [show f + W6 + 32 = (f + W6 + 31) + 1 by omega, FormalRV.QParam.elab_seq]
    refine cost_seq ?_ ?_
    · have hwm : (GExpr.var "wExp").eval E aenv + (GExpr.var "wMul").eval E aenv
          = v "wExp" + v "wMul" := by
        rw [ev "wExp" (by decide) (by decide), ev "wMul" (by decide) (by decide)]
      have h := gMultiplicationRwLoaded_rw_elab_cost (aenv := aenv) E lenv (f + 1)
        (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen")
        (.var "pBase") (.var "wBase") (.var "outBase") (.var "addrZone") (.var "expWire") (.lit 0)
        (.var "m") (.var "numWin") (.var "numWinMul") (.var "tSize") (.var "ctrl")
        (.add cbE (.mul (.var "m") (.var "windowRecords"))) (MapExpr.gen (.var "#i")) rfl tT hTT
        (by rw [hwm]; exact hw2)
      rw [hwm, ev "wExp" (by decide) (by decide), ev "wMul" (by decide) (by decide),
        ev "W" (by decide) (by decide), ev "bits" (by decide) (by decide),
        ev "gSep" (by decide) (by decide), ev "pieceLen" (by decide) (by decide),
        ev "numWinMul" (by decide) (by decide), ev "tSize" (by decide) (by decide), evm] at h
      rw [show f + W6 + 31 = f + 1 + 6 * (v "wExp" + v "wMul") + 30 by omega]
      exact h
    · rw [show f + W6 + 31 = (f + W6 + 30) + 1 by omega, FormalRV.QParam.elab_forRange, hwin,
        GExpr.eval_lit, Nat.sub_zero]
      refine FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
        (fun i => cellCost ((k * v "wExp" + i) % v "nA")) (fun i => ?_) _
      rw [show f + W6 + 30 = (f + W6 + 25) + 5 by omega]
      refine cell_elab_cost _ _ lenv aenv cbE _ ?_
      have ei : (GExpr.var "i").eval (("i", 0 + i) :: E) aenv = i := by
        rw [var_self]; omega
      have e2 : ∀ s, "i" ≠ s → "m" ≠ s → s ≠ "dim" →
          (GExpr.var s).eval (("i", 0 + i) :: E) aenv = v s :=
        fun s hi hm hd => by rw [var_under "i" s _ E aenv hi]; exact ev s hm hd
      have em : (GExpr.var "m").eval (("i", 0 + i) :: E) aenv = k := by
        rw [var_under "i" "m" _ E aenv (by decide)]; exact evm
      simp only [GExpr.eval_add, GExpr.eval_mod, GExpr.eval_mul, GExpr.eval_lit]
      rw [em, ei, e2 "wExp" (by decide) (by decide) (by decide),
        e2 "nA" (by decide) (by decide) (by decide)]
      omega

set_option maxHeartbeats 4000000 in
/-- The inlined driver prices to `zhCost` at every parameter point. -/
theorem zhBody_elab_cost (f : Nat) (env lenv : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (tT : Nat → Nat) (cbE : GExpr)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hw2 : 2 ≤ v "wExp" + v "wMul") :
    (elabAt ResourceProof.geGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 38) env (zhBody cbE)).costN? 0 lenv aenv
      = some (zhCost v tT) := by
  set W6 := 6 * (v "wExp" + v "wMul") with hW6
  have ev : ∀ s, s ≠ "dim" → (GExpr.var s).eval env aenv = v s := hargs
  rw [show f + W6 + 38 = (f + W6 + 37) + 1 by omega, zhBody, FormalRV.QParam.elab_seq]
  refine cost_seq ?_ ?_
  · have h := gePrepareRunways_elab_cost (aenv := aenv) env lenv (f + W6 + 15)
      (.var "bits") (.var "cm") (.var "N") (.var "Ninv") (.lit 1) (.var "gSep") (.var "pBase")
      (.var "outBase") (.var "addBase") (MapExpr.gen (.var "#i")) rfl
    rw [ev "bits" (by decide), ev "cm" (by decide), ev "N" (by decide), ev "Ninv" (by decide),
      ev "gSep" (by decide), GExpr.eval_lit] at h
    rw [show f + W6 + 37 = f + W6 + 15 + 22 by omega]
    exact h
  · rw [show f + W6 + 37 = (f + W6 + 36) + 1 by omega, FormalRV.QParam.elab_seq]
    refine cost_seq ?_ ?_
    · have h := gePrepareRunways_elab_cost (aenv := aenv) env lenv (f + W6 + 14)
        (.var "bits") (.var "cm") (.var "N") (.var "Ninv") (.lit 0) (.var "gSep") (.var "wBase")
        (.var "outBase") (.var "addBase") (MapExpr.gen (.var "#i")) rfl
      rw [ev "bits" (by decide), ev "cm" (by decide), ev "N" (by decide), ev "Ninv" (by decide),
        ev "gSep" (by decide), GExpr.eval_lit] at h
      rw [show f + W6 + 36 = f + W6 + 14 + 22 by omega]
      exact h
    · rw [show f + W6 + 36 = (f + W6 + 35) + 1 by omega, FormalRV.QParam.elab_seq]
      refine cost_seq (by rw [show f + W6 + 35 = (f + W6 + 34) + 1 by omega,
        FormalRV.QParam.elab_X]; rfl) ?_
      rw [show f + W6 + 35 = (f + W6 + 34) + 1 by omega, FormalRV.QParam.elab_forRange,
        ev "numMults" (by decide), GExpr.eval_lit, Nat.sub_zero]
      refine FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
        (fun k => windowCost v tT k) (fun k => ?_) _
      rw [show f + W6 + 34 = (f + 1) + 6 * (v "wExp" + v "wMul") + 33 by omega]
      exact window_elab_cost (f + 1) env lenv aenv v tT cbE k hargs hTT hw2

set_option maxHeartbeats 4000000 in
/-- **The parsed call `zhRecycled(cb)` prices to `zhCost`**, in the Zhou program's own gadget
table, at every parameter point: the call is inlined, its body is moved to GE2021's table by
`zhou_arithmetic_elab`, and every statement is priced by GE2021's lemmas. -/
theorem zhRecycled_elab_cost (f : Nat) (env lenv : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (tT : Nat → Nat) (cbE : GExpr)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hw2 : 2 ≤ v "wExp" + v "wMul") :
    (elabAt zhGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 39) env
        (Circ.call "zhRecycled" [cbE] (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
      = some (zhCost v tT) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := zhRecycled_defines
  rw [show f + 6 * (v "wExp" + v "wMul") + 39 = (f + 6 * (v "wExp" + v "wMul") + 38) + 1 by omega,
    FormalRV.QParam.elab_call_idM zhGadgets aenv _ env hfind [cbE] rfl, hparams, hbody]
  have hsub : (zhBody (.var "cb")).substE
      (["cb"].zip ([cbE].map (fun e => GExpr.lit (e.eval env aenv))))
      = zhBody (.lit (cbE.eval env aenv)) := rfl
  rw [hsub, zhou_arithmetic_elab aenv _ env _ (zhBody_calls_imported _)]
  exact zhBody_elab_cost f env lenv aenv v tT _ hargs hTT hw2

/-! ## The Toffoli field -/

private theorem rzCost_toff (k : Nat) : (rzCost k).toff = 0 := by
  unfold rzCost; split <;> rfl

private theorem cellCost_toff (L : Nat) : (cellCost L).toff = 0 := by
  simp [cellCost, ladderCost, cost_add_eq, rzCost_toff]

private theorem prepRwCost_toff (b cm N Ninv k G : Nat) :
    (prepRwCost b cm N Ninv k G).toff = toffPrepN b cm G := by
  simp [prepRwCost, cosetPrepLowCost, insAllCost, cost_add_eq, toffPrepN]

/-- The Toffoli field is the source's `define`s: two preparations and `numMults` two-pass
multiplications, nothing from the Hadamards or the readout cells. -/
theorem zhCost_toff (v : String → Nat) (tT : Nat → Nat)
    (hnw : (v "numWinMul" - 1) * v "wMul"
      ≤ vwWidthN ((v "bits" + v "gSep" - 1) / v "gSep") (v "gSep") (v "pieceLen")) :
    (zhCost v tT).toff = 2 * toffPrepN (v "bits") (v "cm") (v "gSep")
      + v "numMults" * (2 * (v "numWinMul" * toffLookupAddN (v "wExp" + v "wMul") (v "bits")
          (v "gSep") (v "pieceLen")
        + 2 * ((v "bits" + v "gSep" - 1) / v "gSep" - 1) * (2 * (v "pieceLen" - v "gSep" + 1)))) := by
  have hmul : ∀ m, (mulRwCost (v "wExp") (v "wMul") (v "W") (v "bits") (v "gSep") (v "pieceLen") m
      (v "numWinMul") (v "tSize") tT).toff
      = 2 * (v "numWinMul" * toffLookupAddN (v "wExp" + v "wMul") (v "bits") (v "gSep") (v "pieceLen")
        + 2 * ((v "bits" + v "gSep" - 1) / v "gSep" - 1) * (2 * (v "pieceLen" - v "gSep" + 1))) :=
    fun m => (mulRwCost_fields (v "wExp") (v "wMul") (v "W") (v "bits") (v "gSep") (v "pieceLen") m
      (v "numWinMul") (v "tSize") tT tT hnw).1
  simp only [zhCost, windowsCost, windowCost, cellsCost, cost_add_eq, prepRwCost_toff,
    hadamardsCost, cellCost_toff, hmul, Finset.sum_const_zero, Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  ring

/-- Zhou et al.'s Table II point (`w_exp = 3`, `w_mul = 4`, `r_sep = 96`, `r_pad = 43`), with the
Ekerå–Håstad exponent length `nA + ehL = 2026 + 1003` and the window counts the source contract
fixes. -/
def TableTwo (v : String → Nat) : Prop :=
  v "bits" = 2048 ∧ v "wExp" = 3 ∧ v "wMul" = 4 ∧ v "gSep" = 96 ∧ v "cm" = 43
    ∧ v "pieceLen" = 139 ∧ v "nA" = 2026 ∧ v "ehL" = 1003 ∧ v "numMults" = 1010
    ∧ v "numWinMul" = 544

/-- The window counts are the source contract's: `numMults = ceilDiv(nA + ehL, wExp)` and
`numWinMul = ceilDiv(vwWidth(bits, gSep, pieceLen), wMul)` at Table II. -/
theorem tableTwo_counts :
    (2026 + 1003 + 3 - 1) / 3 = 1010
      ∧ (vwWidthN ((2048 + 96 - 1) / 96) 96 139 + 4 - 1) / 4 = 544 := by
  decide

theorem zhCost_toff_at_table_two (v : String → Nat) (tT : Nat → Nat) (hv : TableTwo v) :
    (zhCost v tT).toff = 6902206416 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9, h10⟩ := hv
  rw [zhCost_toff v tT (by rw [h1, h3, h4, h6, h10]; decide), h1, h2, h3, h4, h5, h6, h9, h10]
  decide

/-- **At Table II's point the parsed source has 6,902,206,416 Toffolis**, against the paper's
stated `3 × 10⁹` CCZ (Sec. 3.6): in any environment whose names read Table II's values, the
elaborated call `zhRecycled(cb)` of the parsed file prices, and its Toffoli field is that number. -/
theorem zhou_toffoli_at_table_two (f : Nat) (env lenv : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (tT : Nat → Nat) (cbE : GExpr)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT)) (hv : TableTwo v) :
    ∃ c : Cost, (elabAt zhGadgets aenv (f + 81) env
        (Circ.call "zhRecycled" [cbE] (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv = some c
      ∧ c.toff = 6902206416 := by
  have hw : v "wExp" + v "wMul" = 7 := by rw [hv.2.1, hv.2.2.1]
  refine ⟨zhCost v tT, ?_, zhCost_toff_at_table_two v tT hv⟩
  have h := zhRecycled_elab_cost f env lenv aenv v tT cbE hargs hTT (by omega)
  rw [hw] at h
  exact h

#verify_clean zhRecycled_defines
#verify_clean zhBody_calls_imported
#verify_clean cell_elab_cost
#verify_clean window_elab_cost
#verify_clean zhBody_elab_cost
#verify_clean zhRecycled_elab_cost
#verify_clean zhCost_toff
#verify_clean tableTwo_counts
#verify_clean zhCost_toff_at_table_two
#verify_clean zhou_toffoli_at_table_two

end FormalRV.Audit.Zhou2025.ResourceCount
