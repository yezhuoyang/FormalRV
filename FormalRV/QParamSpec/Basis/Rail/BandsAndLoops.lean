import FormalRV.QParamSpec.Basis.Rail.SumAndProduct

/-!
# Contiguous and strided bands, lowered loops, phase and `Σ`

Reading a contiguous band by index (`writeBits_range`, `update_writeBits_range`), the second driver
`specTriple_of_range_row`, the strided band `q[lo, hi : s)` (`strideWires`,
`update_writeBits_stride`), the ascending and descending loops lowered from `elabAt` to
`c_eval_loop_basis` (`c_eval_forRange_basis`, `c_eval_forRangeDown_basis`), and the scalar and sum
arms of `toVec` (`toVec_smul`, `toVec_sum`, `toVec_add`).
-/

namespace FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix FormalRV.Arithmetic

/-! ## §9 The contiguous band, read by index

§6 gives the AGREEMENT machinery for an arbitrary list of writes, which is what a STRIDED band
needs.  The overwhelmingly common shape in the corpus is simpler and was still missing: a
contiguous `q[0, E)`, where wire `w` holds bit `w` and nothing else is touched.

`gidneyFirst` could enumerate its five wires by hand.  NOTHING PARAMETRIC CAN — `gidneyInterior`'s
band is `q[0, 3*i+5)` and its wires are `3*i-1 … 3*i+4`.  These two rules are what make a
parametric row cost the same as a literal one, and they are stated on `List.range` so that
`Band.wires` reduces to them once, here, rather than in every lane. -/

/-- **READING A WIRE OUT OF A CONTIGUOUS BAND WRITE.**  `q[0, n)` puts bit `w` of the value
    at wire `w`, and leaves every wire at or above `n` exactly as it found it. -/
theorem writeBits_range (v : Nat) : ∀ (n : Nat) (f : BasisFn) (w : Nat),
    writeBits (List.range n) v f w = if w < n then Nat.testBit v w else f w := by
  intro n
  induction n with
  | zero => intro f w; simp [writeBits]
  | succ m ih =>
      intro f w
      have hz : (List.range (m+1)).zipIdx = (List.range m).zipIdx ++ [(m, m)] := by
        rw [List.range_succ, List.zipIdx_append]
        simp
      simp only [writeBits, hz, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hw : w = m
      · subst hw; simp [setAt]
      · have hb : (w == m) = false := by simp [hw]
        simp only [setAt, hb, Bool.false_eq_true, ite_false]
        have hprev := ih f w
        simp only [writeBits] at hprev
        rw [hprev]
        by_cases h2 : w < m
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- …and a contiguous `q[0, E)` names exactly `List.range n`, whatever `E` evaluates to. -/
theorem wires_range_zero (de : DefEnv) (F : Nat) (c : Ctx) (E : SExpr) (n : Nat)
    (hE : SExpr.evalF de F c E = (n : ℂ)) :
    Band.wires de F c (Band.range Space.q (SExpr.lit 0) E) = List.range n := by
  have h0 : toN (SExpr.evalF de F c (SExpr.lit 0)) = 0 := valN_toN (evalF_lit_any _ _ _ _)
  have hn : toN (SExpr.evalF de F c E) = n := valN_toN hE
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [Band.wires, h0, hn, hsp, Bool.false_eq_true, ite_false]
  simp

/-- the two together, in the form a row consumes: the assignment `|e⟩_q[0, E)` prepares. -/
theorem basisOf_range_eval (de : DefEnv) (F : Nat) (c : Ctx) (E e : SExpr) (n v w : Nat)
    (hE : SExpr.evalF de F c E = (n : ℂ)) (he : SExpr.evalF de F c e = (v : ℂ)) :
    basisOf de F c (Writer.ketE e (Band.range Space.q (SExpr.lit 0) E)) (fun _ => false) w
      = if w < n then Nat.testBit v w else false := by
  simp only [basisOf, wires_range_zero de F c E n hE, valN_toN he]
  exact writeBits_range v n _ w

/-- ANTI-VACUITY for §9: `hE`/`he` are INHABITED, and the rule then computes the assignment one
    expects — bit 0 of `5` written across `q[0,3)` is `1`. -/
theorem basisOf_range_is_satisfiable (de : DefEnv) (F : Nat) (c : Ctx) :
    basisOf de F c (Writer.ketE (SExpr.lit 5) (Band.range Space.q (SExpr.lit 0) (SExpr.lit 3)))
        (fun _ => false) 0 = true := by
  rw [basisOf_range_eval de F c (SExpr.lit 3) (SExpr.lit 5) 3 5 0
        (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)]
  decide

/-! ### §9b the ensures cells of a contiguous band — the parametric counterpart of a `rcases` -/

/-- `gidneyFirst` could `rcases` its five ensures cells.  A band of width `3*i+5` has no
    finite case list, so the cells are characterised by MEMBERSHIP instead: every cell of
    `|e⟩_q[0, E)` is `(w, bit w of e)` for some `w < n`. -/
theorem writerCells_range_mem (de : DefEnv) (F : Nat) (c : Ctx) (E e : SExpr) (n v : Nat)
    (hE : SExpr.evalF de F c E = (n : ℂ)) (he : SExpr.evalF de F c e = (v : ℂ)) :
    ∀ p ∈ writerCells de F c (Writer.ketE e (Band.range Space.q (SExpr.lit 0) E)),
      p.1 < n ∧ p.2 = Nat.testBit v p.1 := by
  intro p hp
  simp only [writerCells, wires_range_zero de F c E n hE, valN_toN he,
             List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hq
  simp only [List.length_range, Nat.zero_add] at hlt
  simp only [List.getElem_range, Nat.sub_zero] at hget
  exact ⟨by omega, by simp [hget]⟩

/-! ### §9c Writing one wire of a contiguous band — what a straight-line row open-coded

`gidneyFirst`, `gidneyInterior` and `gidneyLast` each end with a `funext k` and a case split
proving "the update chain equals the band write of the arithmetic value".  All three are instances
of ONE fact: a band write is determined by the BITS of the value it writes, so updating wire `t` to
`w`'s bit `t` turns the band write of `v` into the band write of `w` — provided `v` and `w` agree
off `t`.  That side condition is exactly what a `testBit_*` lemma supplies, and it is the whole
content of those three case splits.

It also says why the band cannot be dropped: OUTSIDE the band both sides are `false`, so a cell
whose target escaped `W` would break the equality on a wire nothing writes. -/

/-- **ONE UPDATE ON A CONTIGUOUS BAND.**  If `w` agrees with `v` on every bit but `t`, then
    writing `w`'s bit `t` onto `v`'s band write yields `w`'s band write. -/
theorem update_writeBits_range (W t v w : Nat) (ht : t < W)
    (hO : ∀ j, j ≠ t → Nat.testBit w j = Nat.testBit v j) :
    update (writeBits (List.range W) v (fun _ => false)) t (Nat.testBit w t)
      = writeBits (List.range W) w (fun _ => false) := by
  funext k
  by_cases hk : k = t
  · subst hk; simp [update, writeBits_range, ht]
  · simp only [update, ite_eq_right hk, writeBits_range]
    by_cases hlt : k < W
    · rw [ite_eq_left hlt, ite_eq_left hlt]; exact (hO k hk).symm
    · rw [ite_eq_right hlt, ite_eq_right hlt]

/-- ANTI-VACUITY for §9c: `hO` is INHABITED at a value that really does differ in one bit —
    `0` and `1` agree everywhere but bit `0` — and the rule then computes.
    The load-bearing discharge is at the INTENDED CALLER, which is what actually detects a
    vacuous hypothesis (`unsatisfiable-hypothesis-passes-every-gate`): `CorpusMeasAdder` §4c's
    `cxAct_band` / `ccxAct_band` meet `hO` from `testBit_cxNat` / `testBit_ccxNat`. -/
theorem update_writeBits_range_is_satisfiable (W : Nat) (hW : 0 < W) :
    update (writeBits (List.range W) 0 (fun _ => false)) 0 (Nat.testBit 1 0)
      = writeBits (List.range W) 1 (fun _ => false) :=
  update_writeBits_range W 0 0 1 hW (by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
    simp [Nat.testBit_succ])


/-! ### §9d The second driver — the corpus's dominant row shape, in one theorem

Rows such as `gidneyFirst`, `gidneyInterior`, `gidneyLast`, `finalCxCascade`, `gidneyForwardProp`
and `gidneyForward` share most of their proof — `rw [X_binders]; intro`, the `withVar` lookups,
`writerCells_range_mem` + `omega` for the ensures conjunct, and the `basisOf` / `wires_range_zero`
rewrite for the assumes.  Only the band's value, the `define`'s value and the channel's action
differ.

`specTriple_of_basis_relabel` (§4) removes the matrix boilerplate.  This removes the binder and
band boilerplate on top of it, for the shape

      ∀ x < bd .  assumes |x⟩_q[0, E)   ensures |V⟩_q[0, E)

which is every contiguous-band basis row in `MeasAdder` and the shape `GE2021` /
`Gidney2025` use throughout.  A row is then three facts and nothing else:
`E` means `W`, `V` means `vNat j`, and the channel carries the band write of `j` to that of
`vNat j`.

Scope: one binder, assumes writer exactly `|x⟩_q[0, E)`.  `Shor` and `Grover` do not fit — their
writers are tensors of `.one`/strided bands at a non-zero base, and need the tensor and stride
counterparts of §9. -/

/-- **A CONTIGUOUS-BAND BASIS ROW IS THREE FACTS.**  Give the band's width, the `ensures`
    value, and the channel's action on a band write; everything else is discharged here. -/
theorem specTriple_of_range_row
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (xv : String) (bd E Vexpr : SExpr) (W : Nat) (vNat : Nat → Nat)
    (hB : b.binders = [(xv, some bd)])
    (hA : b.assumes = some { ket := .w (.ketE (.var xv) (.range .q (.lit 0) E)) })
    (hE : b.ensures = some { ket := .w (.ketE Vexpr (.range .q (.lit 0) E)) })
    (hW : ∀ j : Nat, SExpr.evalF de fuel (c.withVar xv (j : ℂ)) E = (W : ℂ))
    (hV : ∀ j : Nat, SExpr.evalF de fuel (c.withVar xv (j : ℂ)) Vexpr = ((vNat j : Nat) : ℂ))
    (hdim : W ≤ dim)
    (hrun : ∀ j : Nat,
      c_eval C (pureOf dim (writeBits (List.range W) j (fun _ => false)))
        = pureOf dim (writeBits (List.range W) (vNat j) (fun _ => false))) :
    specTriple b de fuel c dim C := by
  refine specTriple_of_basis_relabel b de fuel c dim C _ _
    (fun c' => writeBits (List.range W) (toN (SExpr.evalF de fuel c' Vexpr)) (fun _ => false))
    hA hE rfl rfl ?_
  rw [hB]
  intro j _hj
  set cc := c.withVar xv ((j : Nat) : ℂ) with hcc
  have hlx : SExpr.evalF de fuel cc (SExpr.var xv) = ((j : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by simp [hcc, Ctx.withVar, Ctx.lookupVar])
  have hVj : toN (SExpr.evalF de fuel cc Vexpr) = vNat j := valN_toN (hV j)
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem de fuel cc E Vexpr W (vNat j) (hW j) (hV j) p hp
    refine ⟨by omega, ?_⟩
    simp only [hVj, writeBits_range, ite_eq_left hlt]
    exact hval.symm
  · have hin : basisOf de fuel cc
        (Writer.ketE (SExpr.var xv) (Band.range Space.q (SExpr.lit 0) E)) (fun _ => false)
        = writeBits (List.range W) j (fun _ => false) := by
      simp only [basisOf, wires_range_zero de fuel cc E W (hW j), valN_toN hlx]
    simp only [hin, hVj]
    exact hrun j

/-- ANTI-VACUITY for §9d.  A driver with five hypotheses could be met by nothing and still be
    green; here every one is discharged at a REAL parse — `MeasAdder`'s `finalCxCascade` —
    in `CorpusMeasAdder` §9.  This local witness only shows the shape is inhabited at all: the
    IDENTITY channel on a one-wire band, with `vNat = id`. -/
theorem specTriple_of_range_row_is_satisfiable
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (hd : 1 ≤ dim)
    (hB : b.binders = [("x", some (SExpr.lit 2))])
    (hA : b.assumes = some { ket := .w (.ketE (.var "x") (.range .q (.lit 0) (.lit 1))) })
    (hE : b.ensures = some { ket := .w (.ketE (.var "x") (.range .q (.lit 0) (.lit 1))) }) :
    specTriple b de fuel c dim (Com.cskip : BaseCom dim) :=
  specTriple_of_range_row b de fuel c dim _ "x" _ _ _ 1 id hB hA hE
    (fun _ => evalF_lit_any _ _ _ _)
    (fun j => valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
    hd (fun _ => rfl)

/-! ### §9e The strided band — `q[lo, hi : s)`, which §9 could not read

§9's `writeBits_range` reads a CONTIGUOUS band at base 0.  That is `MeasAdder`'s shape and
essentially nothing else's: `Shor`'s adder writes `|v⟩_q[base+1, base + 2*n : 2)` — a band at a
non-zero base with stride 2 — and 17 of the corpus's 19 remaining basis rows are in that file.
Without this section none of them can even state its `assumes`.

ONE NOTION, NOT TWO.  `strideWires a st n` covers both: the contiguous band is `st = 1`, and
`strideWires_zero_one` pins §9's `List.range n` as the `a = 0, st = 1` case, so this is a
generalisation of §9 rather than a second rail beside it.

Stated as the two facts a row actually uses — READ AT A CELL and UNTOUCHED OFF THE BAND — rather
than as one `if` over a divisibility test.  Both avoid division entirely, which matters because
`omega` cannot reason about `/` or `%` by a VARIABLE stride. -/

/-- the wires a band of `n` cells at base `a` and stride `st` names, LSB-first. -/
def strideWires (a st n : Nat) : List Nat := (List.range n).map (fun j => a + st * j)

theorem mem_strideWires (a st n w : Nat) :
    w ∈ strideWires a st n ↔ ∃ j, j < n ∧ w = a + st * j := by
  simp only [strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem mem_strideWires_at (a st n j : Nat) (hj : j < n) : a + st * j ∈ strideWires a st n :=
  (mem_strideWires a st n _).mpr ⟨j, hj, rfl⟩

/-- at stride `1` the band is the interval `[a, a + n)`. -/
theorem mem_stride1 (a n w : Nat) : w ∈ strideWires a 1 n ↔ a ≤ w ∧ w < a + n := by
  simp only [strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨w - a, by omega, by omega⟩

/-- at stride `3` the band is the wires of `[a, a + 3n)` at offset `0` mod `3`. -/
theorem mem_stride3 (a n q : Nat) :
    q ∈ strideWires a 3 n ↔ a ≤ q ∧ q < a + 3 * n ∧ (q - a) % 3 = 0 := by
  rw [mem_strideWires]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨(q - a) / 3, by omega, by omega⟩

theorem strideWires_length (a st n : Nat) : (strideWires a st n).length = n := by
  simp [strideWires]

/-- **§9 IS THE `a = 0, st = 1` CASE** — the two sections are one notion. -/
theorem strideWires_zero_one (n : Nat) : strideWires 0 1 n = List.range n := by
  simp [strideWires]

theorem strideWires_succ (a st m : Nat) :
    strideWires a st (m+1) = strideWires a st m ++ [a + st * m] := by
  simp [strideWires, List.range_succ]

/-- **READING A WIRE OUT OF A STRIDED BAND WRITE.**  Cell `j` holds bit `j`.
    `0 < st` is what makes the cells DISTINCT; at `st = 0` every cell is the same wire and only
    the last write survives. -/
theorem writeBits_stride_at (a st v : Nat) (hst : 0 < st) :
    ∀ (n : Nat) (f : BasisFn) (j : Nat), j < n →
      writeBits (strideWires a st n) v f (a + st * j) = Nat.testBit v j := by
  intro n
  induction n with
  | zero => intro f j hj; omega
  | succ m ih =>
      intro f j hj
      have hz : (strideWires a st (m+1)).zipIdx
          = (strideWires a st m).zipIdx ++ [(a + st * m, m)] := by
        rw [strideWires_succ, List.zipIdx_append, strideWires_length]
        simp
      simp only [writeBits, hz, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hj' : j = m
      · subst hj'; simp [setAt]
      · have hb : ((a + st * j) == (a + st * m)) = false := by
          simp
          exact ⟨hj', by omega⟩
        simp only [setAt, hb, Bool.false_eq_true, ite_false]
        exact ih f j (by omega)

/-- …and a wire the band does NOT name keeps its old value.  No `0 < st` needed: this is
    the `foldl_setAt_notMem` direction, which never has to distinguish the cells. -/
theorem writeBits_stride_off (a st v : Nat) :
    ∀ (n : Nat) (f : BasisFn) (w : Nat),
      (∀ i, i < n → w ≠ a + st * i) →
      writeBits (strideWires a st n) v f w = f w := by
  intro n
  induction n with
  | zero => intro f w _; rfl
  | succ m ih =>
      intro f w h
      have hz : (strideWires a st (m+1)).zipIdx
          = (strideWires a st m).zipIdx ++ [(a + st * m, m)] := by
        rw [strideWires_succ, List.zipIdx_append, strideWires_length]
        simp
      simp only [writeBits, hz, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hb : (w == (a + st * m)) = false := by simp [h m (by omega)]
      simp only [setAt, hb, Bool.false_eq_true, ite_false]
      exact ih f w (fun i hi => h i (by omega))

/-- a CONTIGUOUS band at ANY base — §9's `wires_range_zero` generalised off `lo = 0`. -/
theorem wires_range_q (de : DefEnv) (F : Nat) (c : Ctx) (lo hi : SExpr) (a b : Nat)
    (hlo : SExpr.evalF de F c lo = (a : ℂ)) (hhi : SExpr.evalF de F c hi = (b : ℂ)) :
    Band.wires de F c (Band.range Space.q lo hi) = strideWires a 1 (b - a) := by
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [Band.wires, valN_toN hlo, valN_toN hhi, hsp, Bool.false_eq_true, ite_false]
  simp [strideWires]

/-- …and the STRIDED band.  The cell count is `⌈(hi-lo)/st⌉`, written as
    `(b - a + st - 1) / st` exactly as `Band.wires` computes it — a row must not re-derive it. -/
theorem wires_strided_q (de : DefEnv) (F : Nat) (c : Ctx) (lo hi s : SExpr) (a b st : Nat)
    (hlo : SExpr.evalF de F c lo = (a : ℂ)) (hhi : SExpr.evalF de F c hi = (b : ℂ))
    (hs : SExpr.evalF de F c s = (st : ℂ)) (hst : 0 < st) :
    Band.wires de F c (Band.strided Space.q lo hi s)
      = strideWires a st ((b - a + st - 1) / st) := by
  have hsp : ((Space.q == Space.c) = false) := by decide
  have hst0 : (st == 0) = false := by simp; omega
  simp only [Band.wires, valN_toN hlo, valN_toN hhi, valN_toN hs, hsp, hst0,
             Bool.false_eq_true, ite_false]
  simp [strideWires]

/-- the CELL COUNT of `q[qb, qb + st*n : st)` is `n`.  `Band.wires` computes
    `⌈(hi-lo)/st⌉` as `(b - a + st - 1) / st`, and a row must not re-derive it — but it does have
    to be SHOWN equal to `n`, and that needs `0 < st` (at `st = 0` the band is empty). -/
theorem stride_cells (n st : Nat) (hst : 0 < st) : (st * n + st - 1) / st = n := by
  have he : st * n + st - 1 = (st - 1) + st * n := by omega
  rw [he, Nat.add_mul_div_left _ _ hst, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- a cell of a STRIDED band's `zipIdx`. -/
theorem stride_zipIdx_mem (a st n : Nat) (q : Nat × Nat)
    (hq : q ∈ (strideWires a st n).zipIdx) : q.2 < n ∧ q.1 = a + st * q.2 := by
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hq
  simp only [strideWires, List.length_map, List.length_range, Nat.zero_add] at hlt
  simp only [strideWires, List.getElem_map, List.getElem_range, Nat.sub_zero] at hget
  exact ⟨hlt, hget⟩

/-- **A BAND WRITE ONLY READS THE BITS IT HAS CELLS FOR.**  Two values agreeing below `n`
    give the SAME band write.  This is what lets a row quote `Nat.xor` (which `omega` and
    `Nat.testBit_xor` understand) while its `ensures` says `xorN` (which is a `define`): the two
    are equal on bits `< n` and the band never looks higher. -/
theorem writeBits_stride_congr (a st n : Nat) (hst : 0 < st) (V W : Nat) (f : BasisFn)
    (h : ∀ j, j < n → Nat.testBit V j = Nat.testBit W j) :
    writeBits (strideWires a st n) V f = writeBits (strideWires a st n) W f := by
  funext x
  by_cases hx : ∃ i, i < n ∧ x = a + st * i
  · obtain ⟨i, hi, rfl⟩ := hx
    rw [writeBits_stride_at a st V hst n f i hi, writeBits_stride_at a st W hst n f i hi]
    exact h i hi
  · push_neg at hx
    rw [writeBits_stride_off a st V n f x (fun i hi he => absurd he (hx i hi)),
        writeBits_stride_off a st W n f x (fun i hi he => absurd he (hx i hi))]

/-- A `Nat`-vs-notation spelling bridge.  Rail's `valN_xor` concludes at `Nat.xor x y` (it is
stated over `Nat`), while core's bit lemmas (`Nat.testBit_xor`, `Nat.xor_zero`) are stated at the
`^^^` notation.  The two are `rfl`, but `rw` matches syntactically and reports "did not find an
occurrence" — which reads like a wrong lemma rather than a spelling.  One `rfl` bridge, used by
every band row; a spelling bridge is a rail fact, not a paper's. -/
theorem nat_xor_eq (x y : Nat) : Nat.xor x y = x ^^^ y := rfl

/-- …and the SAME gap for AND.  `Nat.land` is what `andNN` is written over; core's
`Nat.testBit_land` is stated at `&&&`. -/
theorem nat_land_eq (x y : Nat) : Nat.land x y = x &&& y := rfl

/-- **ONE UPDATE ON A STRIDED BAND** — §9c's twin, at stride 2 (the corpus's only stride).
    Writing `w`'s bit `j` onto `v`'s band write yields `w`'s, provided they agree off bit `j`.

    The base state is ARBITRARY, not `fun _ => false`.  A gadget whose `assumes` is a TENSOR
    (`prepMasked`: `|f⟩_q[flag] ⊗ |u⟩_band`) writes the band on top of the earlier factor, so the
    band write's base carries the control qubit.  Nothing in the proof ever needed the zero base —
    `writeBits_stride_at`/`_off` are already stated over any `f`. -/
theorem update_writeBits_stride (a n v w j : Nat) (base : BasisFn) (hj : j < n)
    (hO : ∀ i, i ≠ j → Nat.testBit w i = Nat.testBit v i) :
    update (writeBits (strideWires a 2 n) v base) (a + 2*j) (Nat.testBit w j)
      = writeBits (strideWires a 2 n) w base := by
  funext x
  by_cases hx : ∃ i, i < n ∧ x = a + 2*i
  · obtain ⟨i, hi, rfl⟩ := hx
    rw [writeBits_stride_at a 2 w (by omega) n _ i hi]
    by_cases hij : i = j
    · subst hij
      simp only [update, eq_self_iff_true, ite_true]
    · have hne : ¬ (a + 2*i = a + 2*j) := by omega
      simp only [update, ite_eq_right hne]
      rw [writeBits_stride_at a 2 v (by omega) n _ i hi]
      exact (hO i hij).symm
  · push_neg at hx
    have hnj : ¬ (x = a + 2*j) := fun h => absurd h (hx j hj)
    simp only [update, ite_eq_right hnj]
    rw [writeBits_stride_off a 2 v n _ x (fun i hi h => absurd h (hx i hi)),
        writeBits_stride_off a 2 w n _ x (fun i hi h => absurd h (hx i hi))]

/-- **A ONE-WIRE BAND, AT ANY EXPRESSION.**  `wires_carry` was this at `.var "base"`;
    `prepMasked` names its control with `.var "flag"`, so the wire expression must stay open. -/
theorem wires_one_q (de : DefEnv) (F : Nat) (c : Ctx) (e : SExpr) (a : Nat)
    (he : SExpr.evalF de F c e = (a : ℂ)) :
    Band.wires de F c (Band.one Space.q e) = [a] := by
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [Band.wires, valN_toN he, hsp, Bool.false_eq_true, ite_false]
  simp

/-- the one-wire WRITE.  `writeBits` closes over `setAt` (a `==` test) and `update` uses
    `=`; the two are propositionally but NOT definitionally equal, so this needs the case split. -/
theorem writeBits_one (w v : Nat) (f : BasisFn) :
    writeBits [w] v f = update f w (Nat.testBit v 0) := by
  funext x
  simp only [writeBits, List.zipIdx, List.foldl_cons, List.foldl_nil, setAt, update]
  by_cases hx : x = w <;> simp [hx]

/-- ANTI-VACUITY for §9e: it COMPUTES.  `|5⟩` over `q[1, 7 : 2)` names wires 1, 3, 5 and
    `5 = 0b101`, so wire 5 (cell 2) is SET. -/
theorem writeBits_stride_is_satisfiable :
    writeBits (strideWires 1 2 3) 5 (fun _ => false) 5 = true := by
  have h := writeBits_stride_at 1 2 5 (by omega) 3 (fun _ => false) 2 (by omega)
  simpa using! h

/-! ## §10 The loop, lowered — the last gap between `elabAt` and `c_eval_loop_basis`

§5 already proves that a fold of RELABELLING CELLS relabels by the corresponding fold
(`c_eval_loop_basis`), and `Elab.elab_forRange` already proves — by `rfl` — that elaborating a
`for` IS `unrollAsc`.  What nothing connected was the LOWERING in between: `unrollAsc` builds a
`Circ` fold and `c_eval_loop_basis` consumes a `Com` fold, and `Circ.toBaseCom` is an `Option`, so
the two could not meet.  That gap is why every `for` row in the corpus was unreachable.

Once this exists a loop row owes exactly what a straight-line row owes: each CELL lowers, and
each CELL relabels.  The trip count stays symbolic throughout — nothing is unrolled at a numeral. -/

/-- **A `Circ` FOLD LOWERS TO THE MATCHING `Com` FOLD.**  Induction on the trip count; the
    `.seq` arm of `toBaseCom` is what makes the step go through, and `some`-ness is preserved
    because every cell is `some` by hypothesis. -/
theorem toBaseCom_unrollAsc (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k)) :
    ∀ n, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off
        = some ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [FormalRV.QParam.unrollAsc_succ, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      show (match (FormalRV.QParam.unrollAsc g m).toBaseCom aenv dim env off,
                  (g m).toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) = _
      rw [ih, hg m]

/-- **THE LOOP ROW'S ONE RULE.**  Give the CELL's lowering and the CELL's basis action, and
    the whole `for` relabels by the fold — at a SYMBOLIC trip count.  This is `toBaseCom_unrollAsc`
    composed with §5's `c_eval_loop_basis`, and it is what a `for` row should cite. -/
theorem c_eval_forRange_basis {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim) (act : Nat → BasisFn → BasisFn)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k))
    (n : Nat)
    -- BOUNDED — see §5: the cell at trip `k` may address wires that only `k < n` keeps inside
    -- `dim`.  The LOWERING (`hg`) is unbounded because it needs no bound; the ACTION is not.
    (hcell : ∀ k, k < n → ∀ f, c_eval (cell k) (pureOf dim f) = pureOf dim (act k f))
    (f : BasisFn) (C : BaseCom dim)
    (hC : (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off = some C) :
    c_eval C (pureOf dim f) = pureOf dim ((List.range n).foldl (fun h k => act k h) f) := by
  rw [toBaseCom_unrollAsc aenv dim env off g cell hg n] at hC
  cases hC
  exact c_eval_loop_basis cell act (List.range n)
    (fun k hk => hcell k (List.mem_range.mp hk)) f

/-- ANTI-VACUITY for §10, part 1: `hg` is INHABITED — a real cell really does lower. -/
theorem toBaseCom_unrollAsc_is_satisfiable (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    (FormalRV.QParam.unrollAsc (fun _ => Circ.X (.lit 0)) 2).toBaseCom aenv dim env 0
      = some ((List.range 2).foldl
                (fun acc _ => Com.useq acc (Com.embedU (BaseUCom.X (0 + 0)))) Com.cskip) :=
  toBaseCom_unrollAsc aenv dim env 0 _ _ (fun _ => rfl) 2

/-- ANTI-VACUITY for §10, part 2: `hcell` is INHABITED too, so the composite rule is not
    conditional on something unsatisfiable — a two-trip `X` loop flips wire 0 twice. -/
theorem c_eval_forRange_basis_is_satisfiable (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (h0 : 0 < dim) (f : BasisFn) (C : BaseCom dim)
    (hC : (FormalRV.QParam.unrollAsc (fun _ => Circ.X (.lit 0)) 2).toBaseCom aenv dim env 0
            = some C) :
    c_eval C (pureOf dim f)
      = pureOf dim ((List.range 2).foldl (fun h _ => update h 0 (!h 0)) f) :=
  c_eval_forRange_basis aenv env 0 _ (fun _ => Com.embedU (BaseUCom.X (0 + 0)))
    (fun _ h => update h 0 (!h 0)) (fun _ => rfl) 2
    (fun _ _ h => c_eval_x_basis dim 0 h0 h) f C hC


/-! ### §10b The descending loop, lowered — the `Com`-level twin of §10

**§12b SHIPPED `toBaseCom_downFrom_gate` AND NOTHING AT THE PLAIN `Com` LEVEL.**  That one
concludes at `gateCom dim (downGate …)`, i.e. it is only usable by a row that is TRANSPLANTING from
an existing `Gate` tree.  A row whose descending loop has no `Gate` twin — Cain–Xu's
`qclaFanoutInv`, whose cell is an `if` over a tree index — had nothing: §10's `toBaseCom_unrollAsc`
covers `for lo ≤ k < hi` and there was no `for hi > k ≥ lo` counterpart.

A THIRD DISTINCT INDUCTION, and `Elab.lean` says so outright: `downFrom_succ` changes the SEED,
not the tail, so the seed must be generalised.  `unrollAsc` appends at the END (seed-independent),
`unrollHead` prepends and SHIFTS, `downFrom` changes the SEED.  Three shapes, three lemmas.

The fold it produces is over `(List.range n).reverse`, which is exactly what §5's
`c_eval_foldl_basis` already consumes — that rule was stated over an ARBITRARY list precisely so
the loop's DIRECTION is not baked into it.  So the semantics half needs no new induction at all. -/

theorem toBaseCom_downFrom {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k)) :
    ∀ (n : Nat) (seedC : Circ) (seedB : BaseCom dim),
      seedC.toBaseCom aenv dim env off = some seedB →
      (FormalRV.QParam.downFrom g seedC n).toBaseCom aenv dim env off
        = some (((List.range n).reverse).foldl (fun acc k => Com.useq acc (cell k)) seedB) := by
  intro n
  induction n with
  | zero => intro seedC seedB hs; simpa using! hs
  | succ m ih =>
      intro seedC seedB hs
      rw [FormalRV.QParam.downFrom_succ]
      rw [ih (seedC ⨾ g m) (Com.useq seedB (cell m)) (by
        show (match seedC.toBaseCom aenv dim env off, (g m).toBaseCom aenv dim env off with
              | some x, some y => some (Com.useq x y)
              | _, _ => none) = _
        rw [hs, hg m])]
      congr 1
      rw [List.range_succ, List.reverse_append]
      simp

/-- …and from the `skip` seed, which is what `elab_forRangeDown` actually produces. -/
theorem toBaseCom_unrollDown {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k)) (n : Nat) :
    (FormalRV.QParam.unrollDown g n).toBaseCom aenv dim env off
      = some (((List.range n).reverse).foldl
          (fun acc k => Com.useq acc (cell k)) (Com.cskip : BaseCom dim)) :=
  toBaseCom_downFrom aenv env off g cell hg n Circ.skip Com.cskip rfl

/-- **THE DESCENDING LOOP ROW'S ONE RULE**, the exact twin of §10's
    `c_eval_forRange_basis`.  The cell hypothesis is bounded by MEMBERSHIP in
    `(List.range n).reverse` — same list, same elements, so `List.mem_reverse` + `List.mem_range`
    is the one step a use site pays. -/
theorem c_eval_forRangeDown_basis {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim) (act : Nat → BasisFn → BasisFn)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k))
    (n : Nat)
    (hcell : ∀ k, k < n → ∀ f, c_eval (cell k) (pureOf dim f) = pureOf dim (act k f))
    (f : BasisFn) (C : BaseCom dim)
    (hC : (FormalRV.QParam.unrollDown g n).toBaseCom aenv dim env off = some C) :
    c_eval C (pureOf dim f)
      = pureOf dim (((List.range n).reverse).foldl (fun h k => act k h) f) := by
  rw [toBaseCom_unrollDown aenv env off g cell hg n] at hC
  cases hC
  exact c_eval_foldl_basis cell act ((List.range n).reverse)
    (fun k hk => hcell k (List.mem_range.mp (List.mem_reverse.mp hk))) Com.cskip f f rfl

/-- ANTI-VACUITY for §10b: the descending fold really does run its cells in DESCENDING order,
    which is the only thing distinguishing it from §10.  Two trips of `X` on wires `0` and `1`
    produce the fold `[1, 0]`, not `[0, 1]`. -/
theorem toBaseCom_unrollDown_is_descending (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    (FormalRV.QParam.unrollDown (fun k => Circ.X (.lit k)) 2).toBaseCom aenv dim env 0
      = some (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.X (0 + 1))))
                (Com.embedU (BaseUCom.X (0 + 0)))) :=
  toBaseCom_unrollDown aenv env 0 _ (fun k => Com.embedU (BaseUCom.X (0 + k))) (fun _ => rfl) 2

/-! ## §11 Phase and Σ — the two arms `specTriple`'s state-equality branch needs -/

/-- **A SCALAR KET IS THAT SCALAR TIMES THE KET.**  `e * ket` multiplies every amplitude in
    `Ket.denote`'s list, and `toVec` is a `•`-weighted sum over that list, so the scalar factors
    straight out. -/
theorem toVec_smul (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (e : SExpr) (k : Ket) :
    Ket.toVec de fuel c dim (.smul e k)
      = (SExpr.evalF de fuel c e) • Ket.toVec de fuel c dim k := by
  simp only [Ket.toVec, Ket.denote, List.map_map, List.smul_sum, Function.comp_def, SemigroupAction.mul_smul]

/-- the list fact `List.sum_flatMap` does not have: a flattened sum is the sum of the sums. -/
theorem sum_flatMap {α β : Type*} [AddMonoid β] (l : List α) (g : α → List β) :
    (l.flatMap g).sum = (l.map (fun x => (g x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- A matrix distributes over a `List.sum` of vectors.  `toVec_sum` below hands a Σ row a
`List.map … |>.sum`, and a conjugation row then has to push its matrix inside — this is that
step.  It is shared by the Grover and `Gidney2025.prog` `cxCascade` rows. -/
theorem mul_list_sum {dim : Nat} {ι : Type*} (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (v : ι → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (l : List ι) :
    M * (l.map v).sum = (l.map (fun j => M * v j)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, Matrix.mul_add, ih]

/-- **A Σ KET IS THE SUM OF ITS INSTANCES.**  `Σ v < e . ket` is CONCATENATION of the
    branches (`Ket.denote`'s `flatMap`), and `toVec`'s sum distributes over concatenation. -/
theorem toVec_sum (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (v : String) (bd : SExpr) (k : Ket) :
    Ket.toVec de fuel c dim (.sum v bd k)
      = ((List.range (toN (SExpr.evalF de fuel c bd))).map
           (fun j => Ket.toVec de fuel (c.withVar v (j : ℂ)) dim k)).sum := by
  simp only [Ket.toVec, Ket.denote, List.map_flatMap, sum_flatMap, List.map_map,
             Function.comp_def]

/-- **A SUM OF KETS IS THE SUM OF THEIR VECTORS.**  `Ket.denote`'s `.add` arm is
    CONCATENATION, and `toVec`'s `List.sum` distributes over it.

    THE THIRD ARM, AND THE LAST ONE `§11` WAS MISSING.  `Ket` has five constructors — `w`,
    `smul`, `sum`, `add`, `ampAt` — and this section covered only `smul` and `sum`.  `rzLadder`'s
    `assumes {{ |0⟩_q[q0] + |1⟩_q[q0] }}` is a `.add`, and it is the first row to need it.
    `ampAt` (`α(x)`, which `gadgetPaper` needs) is STILL uncovered — it reads `Ctx.lookupAmp`
    and has no lemma here. -/
theorem toVec_add (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (l r : Ket) :
    Ket.toVec de fuel c dim (.add l r)
      = Ket.toVec de fuel c dim l + Ket.toVec de fuel c dim r := by
  simp only [Ket.toVec, Ket.denote, List.map_append, List.sum_append]

/-- ANTI-VACUITY: it COMPUTES, and on a pair that is not a scalar multiple of one another —
    a witness at `l = r` would be met by `2 • toVec l` and would not exercise the concatenation. -/
theorem toVec_add_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    Ket.toVec de fuel c dim
        (.add (.w (.ketConst false (.one .q (.lit 0)))) (.w (.ketConst true (.one .q (.lit 0)))))
      = Ket.toVec de fuel c dim (.w (.ketConst false (.one .q (.lit 0))))
        + Ket.toVec de fuel c dim (.w (.ketConst true (.one .q (.lit 0)))) :=
  toVec_add de fuel c dim _ _

/-- ANTI-VACUITY: both rules COMPUTE; neither is conditional on anything unsatisfiable. -/
theorem toVec_smul_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (k : Ket) :
    Ket.toVec de fuel c dim (.smul (SExpr.lit 2) k)
      = (((2 : Nat)) : ℂ) • Ket.toVec de fuel c dim k := by
  rw [toVec_smul, evalF_lit_any]

theorem toVec_sum_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (k : Ket)
    (hb : toN (SExpr.evalF de fuel c (SExpr.lit 1)) = 1) :
    Ket.toVec de fuel c dim (.sum "j" (SExpr.lit 1) k)
      = Ket.toVec de fuel (c.withVar "j" ((0 : Nat) : ℂ)) dim k := by
  rw [toVec_sum, hb]
  simp

end FormalRV.QParamSpec.BasisRail
