/-
  FormalRV.QParamSpec.Basis.MeasBasis — ★★★★★★ **A MEASURING CELL IS A BASIS MAP, SO IT RIDES
  THE ORDINARY BASIS RAIL.**

  ⚠⚠⚠ **THE BASIS RAIL WAS NEVER RESTRICTED TO UNITARY CIRCUITS, AND THE WHOLE CORPUS HAS BEEN
  READ AS IF IT WERE.**  `BasisRail` §5's `c_eval_loop_basis` asks of a cell exactly one thing —

      ∀ f, c_eval (cell k) (pureOf dim f) = pureOf dim (act k f)

  — and NOTHING about the cell being a gate.  `Com.meas` satisfies it: on a basis state the outcome
  is determined, so the measurement is an `if`, not a sum (`CircMeasuredRailBridge`'s
  `c_eval_meas_pureOf`, which has been in the tree the whole time).

  ⇒ `scripts/surveys/survey_basis_rows.py`'s `basis` column, which EXCLUDES any gadget that transitively
  measures, is more conservative than the rail it is named after.  A measuring gadget whose
  `ensures` is a basis writer can be closed by §4 `specTriple_of_basis_relabel` like any other row
  — no release calculus, no stabilisation arm, no density-matrix algebra.  See
  [[basis-column-means-one-rail-not-reachability]].

  ★ WHAT IS HERE: the three spelling bridges the rail needs to talk to the measured column, the
  measure-and-copy CELL of `cxExpMeasure`/`gExpAllMeasure`, and what that cell does per wire.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMeasuredRailBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisMeasBasis

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (c_eval_meas_pureOf)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §1 THE SPELLING BRIDGES

⚠⚠ **TWO `pureOf`s LIVE IN THIS TREE** — `CircTwoRailBridge.pureOf` (what the measured column is
stated at) and `BasisRail.pureOf` (what every corpus row uses).  They are DEFEQ, both being
`f_to_vec dim f * (f_to_vec dim f)ᴴ`, but `rw` matches SYNTACTICALLY and will not cross the gap.
Likewise Rail states its two gate corollaries at the unfolded `f_to_vec … * …ᴴ` rather than at
`pureOf` — `pureOf` is defined LATER in that file than they are.

★ So the bridge is taken ONCE, here, and every lemma below is stated at `BasisRail.pureOf`. -/

/-- ★★★★★ **ON A BASIS STATE, `Com.meas` IS AN `if`** — at Rail's `pureOf` spelling. -/
theorem c_eval_meas_pure (dim n : Nat) (hn : n < dim) (A B : BaseCom dim) (f : BasisFn) :
    c_eval (Com.meas n A B) (pureOf dim f)
      = if f n then c_eval A (pureOf dim f) else c_eval B (pureOf dim f) :=
  c_eval_meas_pureOf dim n hn A B f

-- ★ `c_eval_x_pure` / `c_eval_cx_pure` / `c_eval_ccx_pure` MOVED TO `BasisRail`, beside
--   `pureOf` — they are about Rail's own gate corollaries and TWO lanes were restating them.

/-! ## §2 THE MEASURE-AND-COPY CELL — `measure q ↦ c[s]; when c[s]: CX(q,t); X(q)`

This is the cell of `CainXu2026.prog`'s `cxExpMeasure` and `GE2021.prog`'s
`gExpAllMeasure`, which are BYTE-IDENTICAL gadget AND spec.  It measures `q`, records the outcome
on wire `s`, and on outcome `1` copies `q` into `t` and clears `q`.

⚠ THE ACT MIRRORS THE CIRCUIT LITERALLY, `let`s and all — including reading `q` back out of the
state the `CX` has ALREADY written (`f2 q`, not `f1 q`).  They are equal when `q ≠ t`, but writing
the simplified form here would make the definition a CLAIM about the circuit rather than a
transcription of it, and `emCell_basis` below would stop being a check of the CIRCUIT.  §3 states
what the cell DOES as theorems, which is where a simplification belongs. -/

noncomputable def emAct (q c t : Nat) (f : BasisFn) : BasisFn :=
  let f1 := if f q then update f c (!f c) else f
  if f1 c then
    let f2 := update f1 t (xor (f1 t) (f1 q))
    update f2 q (!f2 q)
  else f1

/-- the cell, LOWERED — the shape `Circ.measure ⨾ Circ.cif` produces at `off = 0`. -/
noncomputable def emCellCom (dim q c t : Nat) : BaseCom dim :=
  Com.useq (Com.meas q (Com.embedU (BaseUCom.X c)) Com.cskip)
    (Com.meas c (Com.useq (Com.embedU (BaseUCom.CNOT q t)) (Com.embedU (BaseUCom.X q)))
      Com.cskip)

/-- ★★★★★★ **THE CELL IS A BASIS MAP.**  Everything the row needs about the measurement is in
here; above this line the corpus's ordinary `c_eval_loop_basis` takes over. -/
theorem emCell_basis (dim q c t : Nat) (hq : q < dim) (hc : c < dim) (ht : t < dim)
    (hqt : q ≠ t) (f : BasisFn) :
    c_eval (emCellCom dim q c t) (pureOf dim f) = pureOf dim (emAct q c t f) := by
  show c_eval (Com.meas c _ _) (c_eval (Com.meas q _ _) (pureOf dim f)) = _
  rw [c_eval_meas_pure dim q hq _ _ f]
  unfold emAct
  by_cases hfq : f q = true
  · rw [if_pos hfq]
    simp only [hfq, if_true]
    rw [c_eval_x_pure dim c hc f, c_eval_meas_pure dim c hc _ _ _]
    by_cases h1 : (update f c (!f c)) c = true
    · rw [if_pos h1, if_pos h1]
      show c_eval (Com.embedU (BaseUCom.X q)) (c_eval (Com.embedU (BaseUCom.CNOT q t)) _) = _
      rw [c_eval_cx_pure dim q t hq ht hqt _, c_eval_x_pure dim q hq _]
    · rw [if_neg h1, if_neg h1]; rfl
  · simp only [Bool.not_eq_true] at hfq
    rw [if_neg (by simp [hfq])]
    simp only [hfq, Bool.false_eq_true, if_false]
    show c_eval (Com.meas c _ _) (pureOf dim f) = _
    rw [c_eval_meas_pure dim c hc _ _ f]
    by_cases h1 : f c = true
    · rw [if_pos h1, if_pos h1]
      show c_eval (Com.embedU (BaseUCom.X q)) (c_eval (Com.embedU (BaseUCom.CNOT q t)) _) = _
      rw [c_eval_cx_pure dim q t hq ht hqt _, c_eval_x_pure dim q hq _]
      -- ⚠ the earlier `simp only [hfq]` normalised the RIGHT side only.
      rw [hfq]
    · rw [if_neg h1, if_neg h1]; rfl

/-! ## §3 WHAT THE CELL DOES, FROM A CLEAN SLOT

★ The three facts a row reads off, each stated at the hypothesis it actually needs.  ⚠ `hs : f c =
false` is the RECORD-SLOT cleanliness the `.prog`'s own `requires` supplies (and which four paper
blocks were missing until 2026-08-26 — see the ⚠ notes in the three `.prog`s). -/

/-- the RECORD slot ends holding the measured bit. -/
theorem emAct_slot (q c t : Nat) (f : BasisFn) (hs : f c = false) (hqc : q ≠ c) (hct : c ≠ t) :
    emAct q c t f c = f q := by
  unfold emAct
  split_ifs <;> simp_all [update, Ne.symm hqc, Ne.symm hct]

/-- the MEASURED wire is released to `|0⟩`. -/
theorem emAct_src (q c t : Nat) (f : BasisFn) (hs : f c = false) (hqc : q ≠ c) (hqt : q ≠ t) :
    emAct q c t f q = false := by
  unfold emAct
  split_ifs <;> simp_all [update, hqc, hqt]

/-- the TARGET wire receives the measured bit, from a clean target. -/
theorem emAct_tgt (q c t : Nat) (f : BasisFn) (hs : f c = false) (htz : f t = false)
    (hqc : q ≠ c) (hqt : q ≠ t) (hct : c ≠ t) :
    emAct q c t f t = f q := by
  unfold emAct
  split_ifs <;> simp_all [update, Ne.symm hqt, Ne.symm hct, hqc]

/-- ★ a wire the cell never names is untouched. -/
theorem emAct_off (q c t : Nat) (f : BasisFn) (w : Nat)
    (hwq : w ≠ q) (hwc : w ≠ c) (hwt : w ≠ t) :
    emAct q c t f w = f w := by
  unfold emAct
  split_ifs <;> simp_all [update, hwq, hwc, hwt]

/-! ## §4 THE LOOP — `N` cells over three unit-stride bands

★ The whole `cxExpMeasure` / `gExpAllMeasure` circuit, classically.  ⚠ Stated over THREE ABSTRACT
bases so it is a fact about the shape, not about either paper: `EW` the measured band, `CB` the
record band, `RB` the target band. -/

noncomputable def emFold (EW CB RB : Nat) (m : Nat) (f : BasisFn) : BasisFn :=
  (List.range m).foldl (fun g k => emAct (EW + k) (CB + k) (RB + k) g) f

theorem emFold_zero (EW CB RB : Nat) (f : BasisFn) : emFold EW CB RB 0 f = f := rfl

theorem emFold_succ (EW CB RB m : Nat) (f : BasisFn) :
    emFold EW CB RB (m + 1) f
      = emAct (EW + m) (CB + m) (RB + m) (emFold EW CB RB m f) := by
  unfold emFold
  rw [List.range_succ, List.foldl_append]
  rfl

/-- ★★★★★★ **THE INVARIANT.**  After `m` trips the first `m` indices have MOVED — the measured
band is released, and BOTH the record band and the target band carry the bit — while the indices
from `m` on are still exactly as they started.

⚠ THE THREE SEPARATIONS ARE THE BLOCK'S OWN `requires`, and two of them were MISSING from the
`.prog` until 2026-08-26 (`cb` was not mentioned at all).  Without `hEC`/`hRC` this is FALSE, not
merely unprovable: at `CB = EW` the record write resets the wire it measured and the `when` never
fires. -/
theorem emFold_bands (EW CB RB N e : Nat) (f : BasisFn)
    (hEC : ∀ a b : Nat, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b : Nat, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b : Nat, a < N → b < N → EW + a ≠ RB + b)
    (hE : ∀ i : Nat, i < N → f (EW + i) = Nat.testBit e i)
    (hR : ∀ i : Nat, i < N → f (RB + i) = false)
    (hC : ∀ i : Nat, i < N → f (CB + i) = false) :
    ∀ m : Nat, m ≤ N → ∀ i : Nat, i < N →
        emFold EW CB RB m f (EW + i) = (if i < m then false else Nat.testBit e i)
      ∧ emFold EW CB RB m f (RB + i) = (if i < m then Nat.testBit e i else false)
      ∧ emFold EW CB RB m f (CB + i) = (if i < m then Nat.testBit e i else false) := by
  intro m
  induction m with
  | zero =>
      intro _ i hi
      rw [emFold_zero]
      simp only [Nat.not_lt_zero, if_false]
      exact ⟨hE i hi, hR i hi, hC i hi⟩
  | succ n ih =>
      intro hn i hi
      have hnN : n < N := by omega
      obtain ⟨ihE, ihR, ihC⟩ := ih (by omega) i hi
      rw [emFold_succ]
      set g : BasisFn := emFold EW CB RB n f with hg
      -- the three wires trip `n` names, and the slot it starts from
      have hgCn : g (CB + n) = false := by
        have := (ih (by omega) n hnN).2.2
        simpa using this
      have hgRn : g (RB + n) = false := by
        have := (ih (by omega) n hnN).2.1
        simpa using this
      have hgEn : g (EW + n) = Nat.testBit e n := by
        have := (ih (by omega) n hnN).1
        simpa using this
      by_cases hin : i = n
      · subst hin
        refine ⟨?_, ?_, ?_⟩
        · rw [emAct_src (EW + i) (CB + i) (RB + i) g hgCn
              (fun h => hEC i i hi hi h) (fun h => hER i i hi hi h), if_pos (by omega)]
        · rw [emAct_tgt (EW + i) (CB + i) (RB + i) g hgCn hgRn
              (fun h => hEC i i hi hi h) (fun h => hER i i hi hi h)
              (fun h => hRC i i hi hi h.symm), if_pos (by omega), hgEn]
        · rw [emAct_slot (EW + i) (CB + i) (RB + i) g hgCn
              (fun h => hEC i i hi hi h) (fun h => hRC i i hi hi h.symm),
            if_pos (by omega), hgEn]
      · have hne : i ≠ n := hin
        refine ⟨?_, ?_, ?_⟩
        · rw [emAct_off (EW + n) (CB + n) (RB + n) g (EW + i)
              (by omega) (fun h => hEC i n hi hnN h) (fun h => hER i n hi hnN h), ihE]
          by_cases h : i < n
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
        · rw [emAct_off (EW + n) (CB + n) (RB + n) g (RB + i)
              (fun h => hER n i hnN hi h.symm) (fun h => hRC i n hi hnN h) (by omega), ihR]
          by_cases h : i < n
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
        · rw [emAct_off (EW + n) (CB + n) (RB + n) g (CB + i)
              (fun h => hEC n i hnN hi h.symm) (by omega)
              (fun h => hRC n i hnN hi h.symm), ihC]
          by_cases h : i < n
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]

/-- ★ …and a wire OFF all three bands never moves. -/
theorem emFold_off (EW CB RB N : Nat) (f : BasisFn) (w : Nat)
    (hw : ∀ k : Nat, k < N → w ≠ EW + k ∧ w ≠ CB + k ∧ w ≠ RB + k) :
    ∀ m : Nat, m ≤ N → emFold EW CB RB m f w = f w := by
  intro m
  induction m with
  | zero => intro _; rw [emFold_zero]
  | succ n ih =>
      intro hn
      rw [emFold_succ]
      obtain ⟨h1, h2, h3⟩ := hw n (by omega)
      rw [emAct_off (EW + n) (CB + n) (RB + n) _ w h1 h2 h3]
      exact ih (by omega)

/-- ★★★★★★ **THE WHOLE LOOP IS A BASIS MAP** — `BasisRail` §5's `c_eval_loop_basis`, at a
MEASURING cell.  This is the line that makes the point: the loop rule needed no change at all. -/
theorem emLoop_basis (dim EW CB RB N : Nat)
    (hE : ∀ k : Nat, k < N → EW + k < dim)
    (hC : ∀ k : Nat, k < N → CB + k < dim)
    (hR : ∀ k : Nat, k < N → RB + k < dim)
    (hER : ∀ k : Nat, k < N → EW + k ≠ RB + k)
    (f : BasisFn) :
    c_eval ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
        (pureOf dim f)
      = pureOf dim (emFold EW CB RB N f) :=
  c_eval_loop_basis (fun k => emCellCom dim (EW + k) (CB + k) (RB + k))
    (fun k g => emAct (EW + k) (CB + k) (RB + k) g) (List.range N)
    (fun k hk g => by
      have hk' : k < N := List.mem_range.mp hk
      exact emCell_basis dim (EW + k) (CB + k) (RB + k) (hE k hk') (hC k hk') (hR k hk')
        (hER k hk') g)
    f

/-! ## §5 ★★★★★★ THE `cxExpMeasure` / `gExpAllMeasure` ROW, PROVED ONCE

★★ THE TWO BLOCKS ARE BYTE-IDENTICAL — gadget body AND spec — in `CainXu2026.prog` and
`GE2021.prog`.  So the row is proved HERE over an ARBITRARY `SpecBlock` and an ARBITRARY
`GadgetEnv`, and each paper pays three `rfl` pins.  Proving it twice would be the
`composed-columns-were-about-hand-built-circuits` mistake, in its cheapest form.

⚠ THE `requires` OF BOTH BLOCKS WAS FALSE AS WRITTEN until `02893ce9`: neither mentioned `cb`, so
`cb = expWire` was admitted, the record write RESET the wire it had just measured, and the `when`'s
`CX` never fired — the record band came back `|0⟩` for every `e ≠ 0`.  `hEC` and `hRC` below ARE
the repaired conjuncts, and the row is not provable without them. -/

def emNE : SExpr := (SExpr.var "numMults").mul (.var "wExp")
def emExpBand : Band := .range .q (.var "expWire") ((SExpr.var "expWire").add emNE)
def emRecBand : Band := .range .q (.var "recBase") ((SExpr.var "recBase").add emNE)
/-- Physical measurement slots, explicitly fresh in the source assumes. -/
def emRecordBand : Band := .range .q (.var "cb") ((SExpr.var "cb").add emNE)

def emNEg : GExpr := (GExpr.var "numMults").mul (.var "wExp")

/-- the parsed body, verbatim. -/
def emLoop : Circ :=
  Circ.forRange "g" (.lit 0) emNEg
    (Circ.seq
      (Circ.measure ((GExpr.var "expWire").add (.var "g")) ((GExpr.var "cb").add (.var "g")))
      (Circ.cif ((GExpr.var "cb").add (.var "g"))
        (Circ.seq
          (Circ.CX ((GExpr.var "expWire").add (.var "g")) ((GExpr.var "recBase").add (.var "g")))
          (Circ.X ((GExpr.var "expWire").add (.var "g"))))))

/-! ### §5a THE LOWERING — `elab_forRange` then §10's `toBaseCom_unrollAsc` -/

theorem emLower (genv : GadgetEnv) (dim EW CB RB N gf : Nat) (env : VarEnv)
    (hNg : emNEg.eval env [] = N)
    (hEWg : ∀ k : Nat, (GExpr.var "expWire").eval (("g", k) :: env) [] = EW)
    (hCBg : ∀ k : Nat, (GExpr.var "cb").eval (("g", k) :: env) [] = CB)
    (hRBg : ∀ k : Nat, (GExpr.var "recBase").eval (("g", k) :: env) [] = RB)
    (venv : VarEnv := env) (aenv : ArrEnv := []) :
    (elabAt genv aenv (gf + 6) env emLoop).toBaseCom aenv dim venv 0
      = some ((List.range N).foldl
          (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip) := by
  rw [emLoop, FormalRV.QParam.elab_forRange]
  have hcnt : emNEg.eval env aenv - (GExpr.lit 0).eval env aenv = N := by
    change emNEg.eval env [] - 0 = N
    simpa using hNg
  rw [hcnt]
  refine toBaseCom_unrollAsc aenv dim venv 0 _
    (fun k => emCellCom dim (EW + k) (CB + k) (RB + k)) (fun k => ?_) N
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
      FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CX, FormalRV.QParam.elab_X]
  show (some (Com.useq
      (Com.meas (0 + ((GExpr.var "expWire").add (GExpr.var "g")).eval
          (("g", (GExpr.lit 0).eval env [] + k) :: env) [])
        (Com.embedU (BaseUCom.X (((GExpr.var "cb").add (GExpr.var "g")).eval
          (("g", (GExpr.lit 0).eval env [] + k) :: env) []))) Com.cskip)
      (Com.meas (((GExpr.var "cb").add (GExpr.var "g")).eval
          (("g", (GExpr.lit 0).eval env [] + k) :: env) [])
        (Com.useq
          (Com.embedU (BaseUCom.CNOT
            (0 + ((GExpr.var "expWire").add (GExpr.var "g")).eval
              (("g", (GExpr.lit 0).eval env [] + k) :: env) [])
            (0 + ((GExpr.var "recBase").add (GExpr.var "g")).eval
              (("g", (GExpr.lit 0).eval env [] + k) :: env) [])))
          (Com.embedU (BaseUCom.X (0 + ((GExpr.var "expWire").add (GExpr.var "g")).eval
            (("g", (GExpr.lit 0).eval env [] + k) :: env) []))))
        Com.cskip)) : Option (BaseCom dim)) = _
  have h0 : (GExpr.lit 0).eval env [] = 0 := rfl
  have hg : ∀ (nm : String) (base : Nat),
      (∀ x : Nat, (GExpr.var nm).eval (("g", x) :: env) [] = base) →
      ((GExpr.var nm).add (GExpr.var "g")).eval (("g", (GExpr.lit 0).eval env [] + k) :: env) []
        = base + k := by
    intro nm base hb
    show (GExpr.var nm).eval _ [] + (GExpr.var "g").eval _ [] = base + k
    -- ⚠ `h0` FIRST: the binder value arrives as `(lit 0).eval env [] + k`, and `hb` is stated
    --   at a bare `Nat`, so it cannot match until that reduces.
    rw [h0, hb (0 + k)]
    congr 1
    simp [nexpr_eval]
  rw [hg "expWire" EW hEWg, hg "cb" CB hCBg, hg "recBase" RB hRBg]
  -- ⚠ `simp only`, not `rw [Nat.zero_add, …]`: `rw` rewrites ALL instances of each
  --   INSTANTIATION, so the two distinct `0 + (… + k)` shapes take two rewrites and a third
  --   finds nothing and errors.  `0 + a` is not defeq to `a` (`Nat.add` recurses on the SECOND
  --   argument), so this step is real.
  simp only [Nat.zero_add]
  rfl

/-! ### §5b THE ROW -/

/-- ★★★★★★ **`CainXu2026`'s `cxExpMeasure` MEETS ITS SPEC** — the exponent band is released to
`|0⟩` and the record band ends holding `e`, at every `e` the `assumes` can carry. -/
theorem specTriple_of_expMeasure (b : SpecBlock) (genv : GadgetEnv)
    (de : DefEnv) (F : Nat) (c : Ctx) (dim EW CB RB N gf : Nat) (env : VarEnv)
    (hbind : b.binders = [("e", some ((SExpr.lit 2).pow emNE))])
    (hA : b.assumes
      = some { ket := .w (.tensor (.ketConst false emRecordBand)
        (.tensor (.ketE (.var "e") emExpBand) (.ketConst false emRecBand))) })
    (hE : b.ensures
      = some { ket := .w (.tensor (.ketConst false emExpBand) (.ketE (.var "e") emRecBand)) })
    (hEW : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "expWire") = (EW : ℂ))
    (hEWH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) ((SExpr.var "expWire").add emNE)
              = ((EW + N : Nat) : ℂ))
    (hRB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "recBase") = (RB : ℂ))
    (hRBH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) ((SExpr.var "recBase").add emNE)
              = ((RB + N : Nat) : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "e" (j : ℂ)) (SExpr.var "e")) = j)
    (hNg : emNEg.eval env [] = N)
    (hEWg : ∀ k : Nat, (GExpr.var "expWire").eval (("g", k) :: env) [] = EW)
    (hCBg : ∀ k : Nat, (GExpr.var "cb").eval (("g", k) :: env) [] = CB)
    (hRBg : ∀ k : Nat, (GExpr.var "recBase").eval (("g", k) :: env) [] = RB)
    -- ★ THE `requires`, VERBATIM.  `hEC`/`hRC` are the conjuncts added in `02893ce9`.
    (hEd : ∀ k : Nat, k < N → EW + k < dim) (hRd : ∀ k : Nat, k < N → RB + k < dim)
    (hCd : ∀ k : Nat, k < N → CB + k < dim)
    (hER : ∀ a b : Nat, a < N → b < N → EW + a ≠ RB + b)
    (hEC : ∀ a b : Nat, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b : Nat, a < N → b < N → RB + a ≠ CB + b)
    (C : BaseCom dim)
    (hC : (elabAt genv [] (gf + 6) env emLoop).toBaseCom [] dim env 0 = some C) :
    specTriple b de F c dim C := by
  have hCeq : C = (List.range N).foldl
      (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip :=
    Option.some.inj (hC.symm.trans (emLower genv dim EW CB RB N gf env hNg hEWg hCBg hRBg))
  refine specTriple_of_basis_relabel b de F c dim C _ _
    (fun c' => emFold EW CB RB N
      (basisOf de F c' (.tensor (.ketConst false emRecordBand)
        (.tensor (.ketE (.var "e") emExpBand) (.ketConst false emRecBand)))
        (fun _ => false)))
    hA hE rfl rfl ?_
  rw [hbind]
  intro j _hj
  set cx : Ctx := c.withVar "e" ((j : Nat) : ℂ) with hcx
  have hXc : toN (SExpr.evalF de F cx (SExpr.var "e")) = j := by rw [hcx]; exact hX j
  have hEwires : Band.wires de F cx emExpBand = strideWires EW 1 N := by
    rw [emExpBand, wires_range_q de F cx _ _ EW (EW + N) (hEW _) (hEWH _)]
    congr 1; omega
  have hRwires : Band.wires de F cx emRecBand = strideWires RB 1 N := by
    rw [emRecBand, wires_range_q de F cx _ _ RB (RB + N) (hRB _) (hRBH _)]
    congr 1; omega
  -- ★ the `assumes` assignment, unfolded ONCE
  have henc : basisOf de F cx
        (.tensor (.ketConst false emRecordBand)
        (.tensor (.ketE (.var "e") emExpBand) (.ketConst false emRecBand))) (fun _ => false)
      = (strideWires RB 1 N).foldl (fun g w => setAt g w false)
          (writeBits (strideWires EW 1 N) j (fun _ => false)) := by
    change basisOf de F cx
      (.tensor (.ketE (.var "e") emExpBand) (.ketConst false emRecBand))
      (basisOf de F cx (.ketConst false emRecordBand) (fun _ => false)) = _
    rw [basisOf_ketConst_of_agrees de F cx false emRecordBand _ (fun _ _ => rfl)]
    simp only [basisOf, hEwires, hRwires, hXc]
  set enc : BasisFn := (strideWires RB 1 N).foldl (fun g w => setAt g w false)
      (writeBits (strideWires EW 1 N) j (fun _ => false)) with hencdef
  have hmemR : ∀ i : Nat, i < N → RB + i ∈ strideWires RB 1 N := by
    intro i hi
    simp only [strideWires, List.mem_map, List.mem_range]
    exact ⟨i, hi, by omega⟩
  have hoffR : ∀ w : Nat, (∀ i : Nat, i < N → w ≠ RB + i) → w ∉ strideWires RB 1 N := by
    intro w hw hmem
    simp only [strideWires, List.mem_map, List.mem_range] at hmem
    obtain ⟨i, hi, he⟩ := hmem
    exact hw i hi (by omega)
  have hencR : ∀ i : Nat, i < N → enc (RB + i) = false := fun i hi =>
    foldl_setAtBit_mem false _ _ _ (hmemR i hi)
  have hencE : ∀ i : Nat, i < N → enc (EW + i) = Nat.testBit j i := by
    intro i hi
    rw [hencdef, foldl_setAtBit_notMem false _ _ _
      (hoffR (EW + i) (fun b hb => hER i b hi hb)),
      show EW + i = EW + 1 * i from by omega,
      writeBits_stride_at EW 1 j (by omega) N _ i hi]
  have hencC : ∀ i : Nat, i < N → enc (CB + i) = false := by
    intro i hi
    rw [hencdef, foldl_setAtBit_notMem false _ _ _
      (hoffR (CB + i) (fun b hb => fun h => hRC b i hb hi h.symm)),
      writeBits_stride_off EW 1 j N _ (CB + i)
        (fun b hb he => hEC b i hb hi (by omega))]
  -- ★★ THE INVARIANT, ONCE
  have hband := emFold_bands EW CB RB N j enc
    (fun a b ha hb => hEC a b ha hb) (fun a b ha hb => hRC a b ha hb)
    (fun a b ha hb => hER a b ha hb) hencE hencR hencC N (le_refl N)
  -- ⚠ `dsimp only` FIRST: `underBinders … [] cx k` is `k cx` definitionally, so the `act` on the
  --   right is still a BETA-REDEX and `rw [henc]` cannot reach the `basisOf` inside it.
  dsimp only
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [henc, writerCells, hEwires, hRwires, hXc, List.mem_append] at hp ⊢
    rcases hp with hp | hp
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem EW 1 N q hq
      refine ⟨by simp only [hqe]; have := hEd q.2 hlt; omega, ?_⟩
      simp only [hqe, show EW + 1 * q.2 = EW + q.2 from by omega]
      rw [(hband q.2 hlt).1, if_pos hlt]
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem RB 1 N q hq
      refine ⟨by simp only [hqe]; have := hRd q.2 hlt; omega, ?_⟩
      simp only [hqe, show RB + 1 * q.2 = RB + q.2 from by omega]
      rw [(hband q.2 hlt).2.1, if_pos hlt]
  · rw [henc, hCeq]
    exact emLoop_basis dim EW CB RB N hEd hCd hRd (fun k hk => hER k k hk hk) enc

end FormalRV.QParamSpec.BasisMeasBasis

-- reparse-2026-08-29
