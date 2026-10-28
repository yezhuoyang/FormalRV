import FormalRV.Audit.Textbook.Semantic.Composition.Proof.ModularAdder

/-!
# The modular multiplication rows

`modMulConst`'s parse is `modmult_const_gate` and its `assumes` is `modmult_input_F`; the tight
`WellTyped` bound; `modMulConst_correct` and the `modMulConst` row; and the `modMulInPlace` row
`modMulInPlace_correct`, three statements quoted from the existing arithmetic.
-/

open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## §N.28 **`modMulConst`'s PARSE IS `modmult_const_gate`** — the CIRCUIT obligation

§N.26 gave the cell as a gate, §N.27 gave the fold; this joins them.  `toBaseCom_unrollAsc` turns
the `for` into a `List.foldl` of cells, `mcCell_lower_G` says each cell IS `modmult_step_gate`, and
`prefixFold_eq_gateCom` collapses the fold to `modmult_prefix_gate`.  `modmult_const_gate` is that at
`k = bits`, by `rfl`.

**THE CELL LANDS AT `0+k`, NOT `k`** — `elab_forRange` emits `("w", lo+k)` and `lo` is the literal
`0`, but `0 + k` is NOT defeq to `k` at symbolic `k`.  So `mcCell_lower_G` must be STATED at `0+k`
and the `modmult_step_gate` side normalised with `Nat.zero_add` inside the proof.  Stating it at `k`
makes the `show` in `modMulConst_lower_G` fail with a shape error that points at the loop, not at the
cell.

The corpus's map is `MapExpr.gen (GExpr.var "#i")`, which is `MapExpr.idM` UNFOLDED — defeq, so
`cAddModN_lower_gate` (stated with `idM`) applies without a bridge.  The `.prog` writes `@ id()`.

The cell's arguments are EXPRESSIONS in `w`, not literals — `(a*2^w) % N` and
`2+(2*bits+1)+w` — yet `cAddModN_lower_gate`, which is stated for `GExpr.lit` arguments, applies
directly: `elabAt` EVALUATES arguments before instantiating, and the lookup of `"w"` hits the head of
`("w", 0+k) :: env`, so both sides reduce to the same `Nat`. -/

/-- the loop CELL: one `cAddModN` at `base = 2`, `flag = 1`, is `modmult_step_gate`. -/
theorem mcCell_lower_G (dim bits N a k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+19) (("w", 0+k) :: env)
      (Circ.call "cAddModN"
        [GExpr.lit bits, GExpr.lit 2, GExpr.lit N,
         ((GExpr.lit a).mul ((GExpr.lit 2).pow (GExpr.var "w"))).mod (GExpr.lit N),
         ((GExpr.lit 2).add (((GExpr.lit 2).mul (GExpr.lit bits)).add
            (GExpr.lit 1))).add (GExpr.var "w"),
         GExpr.lit 1]
        (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (modmult_step_gate bits N a k)) := by
  have h : modmult_step_gate bits N a k
      = sqir_style_controlledModAddConst_gate bits 2 N
          ((a * 2^(0+k)) % N) (2 + (2*bits+1) + (0+k)) 1 := by
    rw [Nat.zero_add]; rfl
  rw [h]
  exact cAddModN_lower_gate dim bits 2 N ((a * 2^(0+k)) % N)
    (2 + (2*bits+1) + (0+k)) 1 F (("w", 0+k) :: env) venv

/-- **`modMulConst`'s PARSE IS `modmult_const_gate`.** -/
theorem modMulConst_lower_G (dim bits N a F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+21) env
        (Circ.call "modMulConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (modmult_const_gate bits N a)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+19) (("w", 0+k) :: env)
            (Circ.call "cAddModN"
              [GExpr.lit bits, GExpr.lit 2, GExpr.lit N,
               ((GExpr.lit a).mul ((GExpr.lit 2).pow (GExpr.var "w"))).mod (GExpr.lit N),
               ((GExpr.lit 2).add (((GExpr.lit 2).mul (GExpr.lit bits)).add
                  (GExpr.lit 1))).add (GExpr.var "w"),
               GExpr.lit 1]
              (MapExpr.gen (GExpr.var "#i")))) bits).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_unrollAsc [] dim venv 0 _
        (fun k => gateCom dim (modmult_step_gate bits N a k))
        (fun k => mcCell_lower_G dim bits N a k F env venv) bits,
      prefixFold_eq_gateCom]
  rfl

/-! ## §N.29 **`modMulConst`'s `assumes` IS `modmult_input_F`** — the ASSUMES obligation

Six tensor factors, and they tile `[0, 3*bits+3)` EXACTLY: wires 0/1/2, the stride-2 odd band at
3 carrying `v`, the stride-2 even band at 4 carrying zero, and the CONTIGUOUS band at `2*bits+3`
carrying `u`.  `input_F_cases 2 bits q` is precisely the right five-way split — `q < 2`, `q = 2`,
`q = 2+2j+1`, `q = 2+2j+2`, `2*bits+3 ≤ q` — with the last case sub-split on the `u` band.

`modmult_input_F` agrees for a reason worth keeping: wires 0 and 1 come out `false` because
`cuccaro_input_F` returns `false` BELOW its base, and the base here is 2.  The corpus's
`|0⟩_q[0] ⊗ |0⟩_q[1]` is not decoration — it is what makes the two encodings equal off the block.

**`hju : ju < 2^bits` IS NOT NEEDED, and that is a genuine asymmetry.**  `hjv` IS needed (the
strided odd band feeds `input_F_out`, which reads `jv` off-band), but the `u` band is CONTIGUOUS: it
writes exactly `bits` wires and `modmult_input_F` reads `Nat.testBit ju` on exactly those, so both
sides truncate identically and the bound earns nothing.  Contrast
[[arithmetic-layer-already-proves-vanilla-shor]], where the binder bounds were load-bearing off the
band in THREE separate lemmas — check which it is, do not assume.

The `u` band is `strideWires (2*bits+3) 1 bits`, so its reads are at `(2*bits+3) + 1*j` and `1*j`
does NOT reduce at symbolic `j`.  Produce the witness in that exact form (`⟨q - (2*bits+3), _, _⟩`)
rather than rewriting afterwards. -/

abbrev mcOdd : Band := Band.strided Space.q (SExpr.lit 3)
  (((SExpr.lit 2).mul (SExpr.var "bits")).add (SExpr.lit 2)) (SExpr.lit 2)
abbrev mcEven : Band := Band.strided Space.q (SExpr.lit 4)
  (((SExpr.lit 2).mul (SExpr.var "bits")).add (SExpr.lit 3)) (SExpr.lit 2)
abbrev mcU : Band := Band.range Space.q
  (((SExpr.lit 2).mul (SExpr.var "bits")).add (SExpr.lit 3))
  (((SExpr.lit 3).mul (SExpr.var "bits")).add (SExpr.lit 3))

theorem wires_mc_odd (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) (hb1 : 1 ≤ bits) :
    Band.wires de F c mcOdd = strideWires 3 2 bits := by
  rw [wires_strided_q de F c _ _ _ 3 (2*bits+2) 2 (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ (2*bits) 2 (evalF_mul_nat _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) hn)
          (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _) (by omega)]
  congr 1; omega

theorem wires_mc_even (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) (hb1 : 1 ≤ bits) :
    Band.wires de F c mcEven = strideWires 4 2 bits := by
  rw [wires_strided_q de F c _ _ _ 4 (2*bits+3) 2 (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ (2*bits) 3 (evalF_mul_nat _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) hn)
          (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _) (by omega)]
  congr 1; omega

theorem wires_mc_u (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c mcU = strideWires (2*bits+3) 1 bits := by
  rw [wires_range_q de F c _ _ (2*bits+3) (3*bits+3)
        (evalF_add_nat _ _ _ _ _ (2*bits) 3 (evalF_mul_nat _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) hn)
          (evalF_lit_any _ _ _ _))
        (evalF_add_nat _ _ _ _ _ (3*bits) 3 (evalF_mul_nat _ _ _ _ _ 3 bits (evalF_lit_any _ _ _ _) hn)
          (evalF_lit_any _ _ _ _))]
  congr 1; omega

abbrev mcW : Writer :=
  ((((((Writer.ketConst false (Band.one Space.q (SExpr.lit 0))).tensor
      (Writer.ketConst false (Band.one Space.q (SExpr.lit 1)))).tensor
      (Writer.ketConst false (Band.one Space.q (SExpr.lit 2)))).tensor
      (Writer.ketE (SExpr.var "v") mcOdd)).tensor
      (Writer.ketConst false mcEven)).tensor
      (Writer.ketE (SExpr.var "u") mcU))

theorem modMulConst_assumes : shModMulConstReq.assumes = some { ket := Ket.w mcW } := rfl

theorem modMulConst_basisOf (F : Nat) (c : Ctx) (bits ju jv : Nat)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ))
    (hu : toN (SExpr.evalF shDefs F c (SExpr.var "u")) = ju)
    (hv : toN (SExpr.evalF shDefs F c (SExpr.var "v")) = jv)
    (hb1 : 1 ≤ bits) (hjv : jv < 2^bits) :
    basisOf shDefs F c mcW (fun _ => false) = modmult_input_F bits ju jv := by
  show writeBits (Band.wires shDefs F c mcU) (toN (SExpr.evalF shDefs F c (SExpr.var "u")))
        ((Band.wires shDefs F c mcEven).foldl (fun g q => setAt g q false)
          (writeBits (Band.wires shDefs F c mcOdd)
            (toN (SExpr.evalF shDefs F c (SExpr.var "v")))
            ((Band.wires shDefs F c (Band.one Space.q (SExpr.lit 2))).foldl
              (fun g q => setAt g q false)
              ((Band.wires shDefs F c (Band.one Space.q (SExpr.lit 1))).foldl
                (fun g q => setAt g q false)
                ((Band.wires shDefs F c (Band.one Space.q (SExpr.lit 0))).foldl
                  (fun g q => setAt g q false) (fun _ => false)))))) = _
  rw [wires_mc_u shDefs F c bits hn, wires_mc_even shDefs F c bits hn hb1,
      wires_mc_odd shDefs F c bits hn hb1,
      wires_one_q shDefs F c _ 0 (evalF_lit_any _ _ _ _),
      wires_one_q shDefs F c _ 1 (evalF_lit_any _ _ _ _),
      wires_one_q shDefs F c _ 2 (evalF_lit_any _ _ _ _), hu, hv]
  have hz : ([(2:Nat)].foldl (fun g q => setAt g q false)
      ([(1:Nat)].foldl (fun g q => setAt g q false)
        ([(0:Nat)].foldl (fun g q => setAt g q false) (fun _ => false))))
      = (fun _ : Nat => false) := by funext x; simp [setAt]
  rw [hz]
  funext q
  show _ = modmult_input_F bits ju jv q
  -- the RHS, band by band
  have hmmIn : ∀ x, x < 2*bits+3 ->
      modmult_input_F bits ju jv x = cuccaro_input_F 2 false 0 jv x := by
    intro x hx
    show (if x < 2 + 2*bits + 1 then _ else _) = _
    rw [if_pos (by omega)]
  have hmmU : ∀ x, 2*bits+3 <= x -> x < 3*bits+3 ->
      modmult_input_F bits ju jv x = Nat.testBit ju (x - (2*bits+3)) := by
    intro x h1 h2
    show (if x < 2 + 2*bits + 1 then _ else if x < 2 + 2*bits + 1 + bits then _ else _) = _
    rw [if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  have hmmOut : ∀ x, 3*bits+3 <= x -> modmult_input_F bits ju jv x = false := by
    intro x h1
    show (if x < 2 + 2*bits + 1 then _ else if x < 2 + 2*bits + 1 + bits then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega)]
  -- the LHS: the u band is OFF for every wire below 2*bits+3
  have hUoff : ∀ (G : BasisFn) x, x < 2*bits+3 ->
      writeBits (strideWires (2*bits+3) 1 bits) ju G x = G x := by
    intro G x hx
    exact writeBits_stride_off (2*bits+3) 1 ju bits G x (by intro i hi; omega)
  have hEoff : ∀ (G : BasisFn) x, (∀ i, i < bits -> x ≠ 4 + 2*i) ->
      (strideWires 4 2 bits).foldl (fun g q => setAt g q false) G x = G x := by
    intro G x hx
    exact foldl_setAtC_notMem false _ _ x (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact (hx i (List.mem_range.mp hi)).symm)
  rcases input_F_cases 2 bits q with h | h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
  · rw [hUoff _ q (by omega), hEoff _ q (by intro i hi; omega),
        writeBits_stride_off 3 2 jv bits _ q (by intro i hi; omega),
        hmmIn q (by omega), input_F_out 2 bits 0 jv q (Nat.two_pow_pos bits) hjv (Or.inl h)]
  · rw [h, hUoff _ 2 (by omega), hEoff _ 2 (by intro i hi; omega),
        writeBits_stride_off 3 2 jv bits _ 2 (by intro i hi; omega),
        hmmIn 2 (by omega)]
    show false = cuccaro_input_F 2 false 0 jv 2
    simp [cuccaro_input_F]
  · have he : 2 + 2*j + 1 = 3 + 2*j := by omega
    rw [he, hUoff _ (3 + 2*j) (by omega), hEoff _ (3 + 2*j) (by intro i hi; omega),
        writeBits_stride_at 3 2 jv (by omega) bits _ j hj,
        hmmIn (3 + 2*j) (by omega)]
    show _ = cuccaro_input_F 2 false 0 jv (3 + 2*j)
    have : cuccaro_input_F 2 false 0 jv (3 + 2*j) = Nat.testBit jv j := by
      show (if 3 + 2*j < 2 then _ else _) = _
      rw [if_neg (by omega)]
      have h1 : 3 + 2*j - 2 = 2*j + 1 := by omega
      simp only [h1]
      rw [if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    rw [this]
  · have he : 2 + 2*j + 2 = 4 + 2*j := by omega
    rw [he, hUoff _ (4 + 2*j) (by omega)]
    rw [show ((strideWires 4 2 bits).foldl (fun g q => setAt g q false)
          (writeBits (strideWires 3 2 bits) jv (fun _ => false)) (4 + 2*j)) = false from by
      exact foldl_setAtBit_mem false _ _ (4 + 2*j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
    rw [hmmIn (4 + 2*j) (by omega)]
    show false = cuccaro_input_F 2 false 0 jv (4 + 2*j)
    have h1 : 4 + 2*j - 2 = 2*j + 2 := by omega
    show false = (if 4 + 2*j < 2 then _ else _)
    rw [if_neg (by omega)]
    simp only [h1]
    rw [if_neg (by omega), if_neg (by omega)]
    simp
  · by_cases hlt : q < 3*bits+3
    · obtain ⟨j, hj, rfl⟩ : ∃ j, j < bits ∧ q = (2*bits+3) + 1*j :=
        ⟨q - (2*bits+3), by omega, by omega⟩
      rw [writeBits_stride_at (2*bits+3) 1 ju (by omega) bits _ j hj,
          hmmU _ (by omega) (by omega)]
      congr 1; omega
    · rw [writeBits_stride_off (2*bits+3) 1 ju bits _ q (by intro i hi; omega),
          hEoff _ q (by intro i hi; omega),
          writeBits_stride_off 3 2 jv bits _ q (by intro i hi; omega),
          hmmOut q (by omega)]

/-! ## §N.31 **THE TIGHT `WellTyped`** — closing §N.30's dimension gap

§N.30 was proved under `hwide : sqir_modmult_rev_anc bits ≤ dim`, i.e. `3*bits+11 ≤ dim`, which
the block's `requires` (`(4*bits)+3 ≤ dim`) does NOT imply for `bits < 8`.  This proves the gate
well-typed at `3*bits+3` instead — one MORE than its highest wire, the top of the `u` band at
`(2*bits+3) + (bits-1) = 3*bits+2` — so `hwide` disappears and the row closes from the corpus's own
`requires` alone.

Nothing here is new mathematics: every sub-gate ALREADY has a dim-parametric `_wellTyped`
(`sqir_conditionalAddConstGate_wellTyped`, `sqir_style_compareConst_candidate_wellTyped`,
`sqir_conditionalSubConstGate_wellTyped`, `sqir_prepareMaskedConstRead_wellTyped`,
`cuccaro_maj_chain{,_inv}_wellTyped`).  Only `sqir_controlledCompareConst` lacked one, and it is
five conjuncts of lemmas that exist.

**THE SHIPPED `modmult_prefix_gate_wellTyped` IS NOT WRONG, IT IS STATED AT A ROOMIER DIMENSION**
(`sqir_modmult_rev_anc bits = 3*bits + 11`, `CuccaroSQIRStyle.lean:105`).  `Gate.WellTyped.mono`
only ever RAISES a dimension, so it cannot recover the tight bound — the lemma has to be re-derived
from the sub-gates.  Check what dimension a borrowed `WellTyped` concludes at BEFORE building a row
on it; `3*bits+11 ≤ 4*bits+3` silently demands `bits ≥ 8`. -/

theorem ctrlCompare_wellTyped (bits q_start c controlIdx flagPos dim : Nat)
    (hw : q_start + 2*bits + 1 ≤ dim) (hc : controlIdx < dim) (hf : flagPos < dim)
    (hcd : ∀ i, i < bits → controlIdx ≠ q_start + 2*i + 2)
    (hne : q_start + 2*bits ≠ flagPos) :
    Gate.WellTyped dim (sqir_controlledCompareConst bits q_start c controlIdx flagPos) :=
  ⟨sqir_prepareMaskedConstRead_wellTyped bits q_start (2^bits - c) controlIdx dim hw hc hcd,
   cuccaro_maj_chain_wellTyped bits q_start dim hw,
   ⟨by omega, hf, hne⟩,
   cuccaro_maj_chain_inv_wellTyped bits q_start dim hw,
   sqir_prepareMaskedConstRead_wellTyped bits q_start (2^bits - c) controlIdx dim hw hc hcd⟩

theorem modmult_step_gate_wellTyped_tight (bits N a j dim : Nat)
    (hb1 : 1 ≤ bits) (hj : j < bits) (hdim : 3*bits+3 ≤ dim) :
    Gate.WellTyped dim (modmult_step_gate bits N a j) := by
  have hmc : mult_control_idx bits j = 2*bits + 3 + j := by
    show 2 + (2*bits + 1) + j = _; omega
  show Gate.WellTyped dim (sqir_style_controlledModAddConst_gate bits 2 N
      ((a * 2^j) % N) (mult_control_idx bits j) 1)
  unfold sqir_style_controlledModAddConst_gate
  by_cases hz : (a * 2^j) % N = 0
  · rw [if_pos hz]; show 0 < dim; omega
  · rw [if_neg hz]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact sqir_conditionalAddConstGate_wellTyped bits 2 _ (mult_control_idx bits j) dim
        (by omega) (by rw [hmc]; omega) (by intro i hi; rw [hmc]; omega)
    · exact sqir_style_compareConst_candidate_wellTyped bits 2 N 1 dim
        (by omega) (by omega) (by omega)
    · exact sqir_conditionalSubConstGate_wellTyped bits 2 N 1 dim
        (by omega) (by omega) (by intro i hi; omega)
    · exact ctrlCompare_wellTyped bits 2 _ (mult_control_idx bits j) 1 dim
        (by omega) (by rw [hmc]; omega) (by omega)
        (by intro i hi; rw [hmc]; omega) (by omega)
    · exact ⟨by rw [hmc]; omega, by omega, by rw [hmc]; omega⟩

/-- **THE TIGHT `WellTyped`** — at the CORPUS's declared width, not `3*bits+11`. -/
theorem modmult_prefix_gate_wellTyped_tight (bits N a dim : Nat)
    (hb1 : 1 ≤ bits) (hdim : 3*bits+3 ≤ dim) :
    ∀ k, k ≤ bits → Gate.WellTyped dim (modmult_prefix_gate bits N a k) := by
  intro k
  induction k with
  | zero => intro _; show 0 < dim; omega
  | succ n ih =>
      intro hk
      exact ⟨ih (by omega), modmult_step_gate_wellTyped_tight bits N a n dim hb1 (by omega) hdim⟩

/-! ## §N.30 **`modMulConst_correct`** — proved, but NOT YET THE ROW

§12c's transplant driver, `modMulConst_basisOf` for the encoding bridge, and `mcCells` for the
per-cell obligation.  The mathematics is entirely the previous design's:
`modmult_prefix_state_eq_from` then `modmult_acc_spec_from_eq_add_mul_mod`.

✅✅ **THE ROW IS CLOSED** (§N.32).  This was originally proved under a `hwide` hypothesis that the
block's `requires` did not imply; §N.31's tight `WellTyped` removed it.

`valN_mod` carries a `0 < N` side condition that `evalF_add_nat`/`evalF_mul_nat` do not — the arity differs
from its siblings.
The binder bounds arrive as `ju < toN (evalF ((lit 2).pow (var "bits")))`, NOT as `ju < 2^bits`;
`valN_pow` + `valN_toN` convert, and the second binder's context is already `c.withVar "u" ju`. -/

/-! point values of `modmult_input_F`, one per band of the corpus's writer -/
theorem mmI_lt2 (bits ju w q : Nat) (h : q < 2) : modmult_input_F bits ju w q = false := by
  show (if q < 2 + 2*bits + 1 then _ else _) = _
  rw [if_pos (by omega)]; show cuccaro_input_F 2 false 0 w q = false; simp [cuccaro_input_F, h]

theorem mmI_carry (bits ju w : Nat) : modmult_input_F bits ju w 2 = false := by
  show (if 2 < 2 + 2*bits + 1 then _ else _) = _
  rw [if_pos (by omega)]; simp [cuccaro_input_F]

theorem mmI_odd (bits ju w j : Nat) (hj : j < bits) :
    modmult_input_F bits ju w (3 + 2*j) = Nat.testBit w j := by
  show (if 3 + 2*j < 2 + 2*bits + 1 then _ else _) = _
  rw [if_pos (by omega)]
  show cuccaro_input_F 2 false 0 w (3 + 2*j) = _
  show (if 3 + 2*j < 2 then _ else _) = _
  rw [if_neg (by omega)]
  have h1 : 3 + 2*j - 2 = 2*j + 1 := by omega
  simp only [h1]
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1; omega

theorem mmI_even (bits ju w j : Nat) (hj : j < bits) :
    modmult_input_F bits ju w (4 + 2*j) = false := by
  show (if 4 + 2*j < 2 + 2*bits + 1 then _ else _) = _
  rw [if_pos (by omega)]
  show cuccaro_input_F 2 false 0 w (4 + 2*j) = _
  show (if 4 + 2*j < 2 then _ else _) = _
  rw [if_neg (by omega)]
  have h1 : 4 + 2*j - 2 = 2*j + 2 := by omega
  simp only [h1]
  rw [if_neg (by omega), if_neg (by omega)]
  simp

theorem mmI_u (bits ju w j : Nat) (hj : j < bits) :
    modmult_input_F bits ju w ((2*bits+3) + 1*j) = Nat.testBit ju j := by
  show (if (2*bits+3) + 1*j < 2 + 2*bits + 1 then _ else
        if (2*bits+3) + 1*j < 2 + 2*bits + 1 + bits then _ else _) = _
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1; omega

/-- the corpus's `modMulConst` writer, GENERALISED over the accumulator's value expression. -/
abbrev mcWv (val : SExpr) : Writer :=
  ((((((Writer.ketConst false (Band.one Space.q (SExpr.lit 0))).tensor
      (Writer.ketConst false (Band.one Space.q (SExpr.lit 1)))).tensor
      (Writer.ketConst false (Band.one Space.q (SExpr.lit 2)))).tensor
      (Writer.ketE val mcOdd)).tensor
      (Writer.ketConst false mcEven)).tensor
      (Writer.ketE (SExpr.var "u") mcU))

theorem mcW_is_mcWv : mcW = mcWv (SExpr.var "v") := rfl

theorem mcCells (F : Nat) (c : Ctx) (dim bits ju w : Nat) (val : SExpr)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ))
    (hval : toN (SExpr.evalF shDefs F c val) = w)
    (hu : toN (SExpr.evalF shDefs F c (SExpr.var "u")) = ju)
    (hb1 : 1 ≤ bits) (hdim : 3*bits+3 ≤ dim) :
    ∀ p ∈ writerCells shDefs F c (mcWv val),
      p.1 < dim ∧ modmult_input_F bits ju w p.1 = p.2 := by
  intro p hp
  simp only [writerCells, List.mem_append,
    wires_one_q shDefs F c _ 0 (evalF_lit_any _ _ _ _),
    wires_one_q shDefs F c _ 1 (evalF_lit_any _ _ _ _),
    wires_one_q shDefs F c _ 2 (evalF_lit_any _ _ _ _),
    wires_mc_odd shDefs F c bits hn hb1, wires_mc_even shDefs F c bits hn hb1,
    wires_mc_u shDefs F c bits hn, hval, hu, List.mem_map] at hp
  rcases hp with ((((h | h) | h) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := h; fin_cases hx
    exact ⟨by omega, mmI_lt2 bits ju w 0 (by omega)⟩
  · obtain ⟨x, hx, rfl⟩ := h; fin_cases hx
    exact ⟨by omega, mmI_lt2 bits ju w 1 (by omega)⟩
  · obtain ⟨x, hx, rfl⟩ := h; fin_cases hx
    exact ⟨by omega, mmI_carry bits ju w⟩
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 3 2 bits q hq
    exact ⟨by simp only [hqe]; omega, by simp only [hqe]; exact mmI_odd bits ju w q.2 hlt⟩
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 4 2 bits q hq
    exact ⟨by simp only [hqe]; omega, by simp only [hqe]; exact mmI_even bits ju w q.2 hlt⟩
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (2*bits+3) 1 bits q hq
    exact ⟨by simp only [hqe]; omega, by simp only [hqe]; exact mmI_u bits ju w q.2 hlt⟩

abbrev mcEnsE : SExpr :=
  SExpr.mod (SExpr.add (.var "v") (SExpr.mul (.var "a") (.var "u"))) (.var "N")

theorem modMulConst_ensures :
    shModMulConstReq.ensures = some { ket := Ket.w (mcWv mcEnsE) } := rfl

theorem modMulConst_binders :
    shModMulConstReq.binders
      = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("v", some (SExpr.var "N"))] := rfl

set_option maxHeartbeats 4000000 in
theorem modMulConst_correct (F : Nat) (c : Ctx) (dim bits N a : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hdim : 3*bits+3 ≤ dim) :
    specTriple shModMulConstReq shDefs F c dim
      (gateCom dim (modmult_const_gate bits N a)) := by
  refine specTriple_of_gate_transplant shModMulConstReq shDefs F c dim
    (modmult_const_gate bits N a) _ _
    (fun c' => modmult_input_F bits (toN (SExpr.evalF shDefs F c' (.var "u")))
                                    (toN (SExpr.evalF shDefs F c' (.var "v"))))
    rfl modMulConst_ensures rfl rfl
    (modmult_prefix_gate_wellTyped_tight bits N a dim hb1 hdim bits (le_refl _)) ?_
  rw [modMulConst_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hccx
  have hn : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hN : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "N") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  have ha : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "a") = (a : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hac)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hnC : ∀ f, SExpr.evalF shDefs f c (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnc
  have hjuP : ju < 2^bits := by
    rwa [valN_toN (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) (hnC _))] at hju
  have hjvN : jv < N := by
    rwa [valN_toN (valN_var _ _ _ _ N
      (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc))] at hjv
  have hens : toN (SExpr.evalF shDefs F cc mcEnsE) = (jv + a * ju) % N :=
    valN_toN (valN_mod _ _ _ _ _ (jv + a*ju) N
      (evalF_add_nat _ _ _ _ _ jv (a*ju) (hv _) (evalF_mul_nat _ _ _ _ _ a ju (ha _) (hu _))) (hN _) hN0)
  refine ⟨?_, ?_⟩
  · simp only [valN_toN (hu _), valN_toN (hv _)]
    exact modMulConst_basisOf F cc bits ju jv (hn _) (valN_toN (hu _)) (valN_toN (hv _)) hb1
      (by omega)
  · intro p hp
    simp only [valN_toN (hu _), valN_toN (hv _)]
    show _ ∧ Gate.applyNat (modmult_prefix_gate bits N a bits) _ p.1 = p.2
    rw [modmult_prefix_state_eq_from bits N a ju jv bits hb1 hN0 (by omega) h2N hjvN (le_refl _),
        modmult_acc_spec_from_eq_add_mul_mod bits N a ju jv hN0 hjvN hjuP]
    exact mcCells F cc dim bits ju ((jv + a*ju) % N) mcEnsE (hn _) hens
      (valN_toN (hu _)) hb1 hdim p hp

/-! ## §N.32 The `modMulConst` row, closed -/

/-- **THE TWO HALVES MEET** for `modMulConst`. -/
theorem modMulConst_meets_its_spec (F : Nat) (c : Ctx) (dim bits N a : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hdim : 3*bits+3 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+21) env
            (Circ.call "modMulConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shModMulConstReq shDefs F c dim Cm := by
  rw [modMulConst_lower_G] at hC2
  cases hC2
  exact modMulConst_correct F c dim bits N a hnc hNc hac hb1 hN0 h2N hdim

/-- ANTI-VACUITY at a real setting, `hC` from the corpus's OWN lowering.  `bits=3, N=3` keeps
    `2*N ≤ 2^bits` honest (6 ≤ 8) and `dim = 15` is the block's declared `(4*bits)+3`. -/
theorem modMulConst_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((3 : Nat) : ℂ)) (hNc : c.lookupVar "N" = ((3 : Nat) : ℂ))
    (hac : c.lookupVar "a" = ((1 : Nat) : ℂ)) :
    specTriple shModMulConstReq shDefs F c 15 (gateCom 15 (modmult_const_gate 3 3 1)) :=
  modMulConst_meets_its_spec F c 15 3 3 1 hnc hNc hac
    (by omega) (by omega) (by norm_num) (by omega)
    0 [] [] _ (modMulConst_lower_G 15 3 3 1 0 [] [])

/-! ## §N.33 **THE `modMulInPlace` ROW, CLOSED** — three statements, all off the shelf

`modmult_inplace_candidate bits N a ainv` IS the corpus's three statements
(`ModMultDef.lean:72`): `seq (const_gate a) (seq swap_acc_mult (const_gate ((N-ainv)%N)))`.  And
`modmult_inplace_candidate_state_eq` maps `modmult_input_F bits u 0` to
`modmult_input_F bits ((a*u)%N) 0` — exactly the block's `assumes` and `ensures`, accumulator
cleared and all.  No arithmetic was proved here.

The writer differs from `modMulConst`'s in ONE factor: the accumulator band is a `ketConst false`
rather than a `ketE`, because the in-place row starts from a clean accumulator.  Hence `mcW0` /
`mcCells0` alongside `mcWv` / `mcCells`; the five point-value lemmas (`mmI_*`) serve both, which is
why they were factored out.

**`ainv` NEEDS NO `Ctx` BINDING.**  It appears in the CIRCUIT (as the uncompute constant
`(N-ainv)%N`) but never in the spec's `assumes`/`ensures`, so `c.lookupVar "ainv"` is not a
hypothesis of this row — the linter caught it as unused, and removing it is right, not a weakening.
`(a*ainv)%N = 1` is still required: it is what makes the third statement CLEAR the accumulator.

The three statements sit at fuels `F+22, F+21, F+21` from an outer `F+24` (at `F+23` they are
`F+21, F+20, F+20`, and the LAST one then cannot reach `modMulConst_lower_G`'s `_+21`).  Choose the
outer fuel so every statement lands on the offset its cell lemma is stated at.
`rw [toBaseCom_seq]` CANNOT fire — the lemma takes the two sub-lowerings as arguments, and the
goal's `MapExpr.gen (GExpr.var "#i")` / `F+1+21` / literal-vs-expression arguments are defeq but not
syntactic.  Normalise with `show` onto the cell lemmas' exact spelling first. -/

theorem swapCom_eq_gateCom (dim A B : Nat) : swapCom dim A B = gateCom dim (qubit_swap A B) := rfl

theorem swapFold_eq_gateCom (dim bits : Nat) : ∀ k,
    (List.range k).foldl
        (fun acc s => Com.useq acc (swapCom dim (saA s) (saB bits s))) Com.cskip
      = gateCom dim (modmult_swap_acc_mult_aux bits k) := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl

theorem modmult_swap_acc_mult_wellTyped_tight (bits dim : Nat) (hb1 : 1 ≤ bits)
    (hdim : 3*bits+3 ≤ dim) :
    ∀ k, k ≤ bits → Gate.WellTyped dim (modmult_swap_acc_mult_aux bits k) := by
  intro k
  induction k with
  | zero => intro _; show 0 < dim; omega
  | succ n ih =>
      intro hk
      refine ⟨ih (by omega), ?_⟩
      have ht : modmult_target_idx n = 2 + 2*n + 1 := rfl
      have hc : mult_control_idx bits n = 2 + (2*bits + 1) + n := rfl
      exact qubit_swap_wellTyped dim _ _ (by rw [ht]; omega) (by rw [hc]; omega)
        (by rw [ht, hc]; omega)

theorem modmult_inplace_candidate_wellTyped_tight (bits N a ainv dim : Nat)
    (hb1 : 1 ≤ bits) (hdim : 3*bits+3 ≤ dim) :
    Gate.WellTyped dim (modmult_inplace_candidate bits N a ainv) :=
  ⟨modmult_prefix_gate_wellTyped_tight bits N a dim hb1 hdim bits (le_refl _),
   modmult_swap_acc_mult_wellTyped_tight bits dim hb1 hdim bits (le_refl _),
   modmult_prefix_gate_wellTyped_tight bits N ((N - ainv) % N) dim hb1 hdim bits (le_refl _)⟩

theorem modMulInPlace_lower_G (dim bits N a ainv F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+24) env
        (Circ.call "modMulInPlace"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (modmult_inplace_candidate bits N a ainv)) := by
  show (Circ.seq
      (FormalRV.QParam.elabAt shGadgets [] (F+1+21) env
        (Circ.call "modMulConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a] MapExpr.idM))
      (Circ.seq
        (FormalRV.QParam.elabAt shGadgets [] (F+11+10) env
          (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM))
        (FormalRV.QParam.elabAt shGadgets [] (F+21) env
          (Circ.call "modMulConst"
            [GExpr.lit bits, GExpr.lit N, GExpr.lit ((N - ainv) % N)]
            MapExpr.idM)))).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_seq [] venv 0 _ _ _ _
        (modMulConst_lower_G dim bits N a (F+1) env venv)
        (toBaseCom_seq [] venv 0 _ _ _ _
          (by rw [swapAccMult_lower_G dim bits (F+11) env venv,
                  swapFold_eq_gateCom dim bits bits])
          (modMulConst_lower_G dim bits N ((N - ainv) % N) F env venv))]
  rfl

/-- `modMulInPlace`'s writer: the accumulator band is a `ketConst`, not a `ketE`. -/
abbrev mcW0 (uval : SExpr) : Writer :=
  ((((((Writer.ketConst false (Band.one Space.q (SExpr.lit 0))).tensor
      (Writer.ketConst false (Band.one Space.q (SExpr.lit 1)))).tensor
      (Writer.ketConst false (Band.one Space.q (SExpr.lit 2)))).tensor
      (Writer.ketConst false mcOdd)).tensor
      (Writer.ketConst false mcEven)).tensor
      (Writer.ketE uval mcU))

theorem modMulInPlace_assumes :
    shModMulInPlaceReq.assumes = some { ket := Ket.w (mcW0 (SExpr.var "u")) } := rfl

theorem modMulInPlace_ensures :
    shModMulInPlaceReq.ensures
      = some { ket := Ket.w (mcW0 (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))) } := rfl

theorem modMulInPlace_binders :
    shModMulInPlaceReq.binders = [("u", some (SExpr.var "N"))] := rfl

theorem mcCells0 (F : Nat) (c : Ctx) (dim bits ju : Nat) (val : SExpr)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ))
    (hval : toN (SExpr.evalF shDefs F c val) = ju)
    (hb1 : 1 ≤ bits) (hdim : 3*bits+3 ≤ dim) :
    ∀ p ∈ writerCells shDefs F c (mcW0 val),
      p.1 < dim ∧ modmult_input_F bits ju 0 p.1 = p.2 := by
  intro p hp
  simp only [writerCells, List.mem_append,
    wires_one_q shDefs F c _ 0 (evalF_lit_any _ _ _ _),
    wires_one_q shDefs F c _ 1 (evalF_lit_any _ _ _ _),
    wires_one_q shDefs F c _ 2 (evalF_lit_any _ _ _ _),
    wires_mc_odd shDefs F c bits hn hb1, wires_mc_even shDefs F c bits hn hb1,
    wires_mc_u shDefs F c bits hn, hval, List.mem_map] at hp
  rcases hp with ((((h | h) | h) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := h; fin_cases hx
    exact ⟨by omega, mmI_lt2 bits ju 0 0 (by omega)⟩
  · obtain ⟨x, hx, rfl⟩ := h; fin_cases hx
    exact ⟨by omega, mmI_lt2 bits ju 0 1 (by omega)⟩
  · obtain ⟨x, hx, rfl⟩ := h; fin_cases hx
    exact ⟨by omega, mmI_carry bits ju 0⟩
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 3 2 bits q hq
    refine ⟨by simp only [hqe]; omega, ?_⟩
    simp only [hqe]; rw [mmI_odd bits ju 0 q.2 hlt]; simp
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 4 2 bits q hq
    exact ⟨by simp only [hqe]; omega, by simp only [hqe]; exact mmI_even bits ju 0 q.2 hlt⟩
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (2*bits+3) 1 bits q hq
    exact ⟨by simp only [hqe]; omega, by simp only [hqe]; exact mmI_u bits ju 0 q.2 hlt⟩

theorem modMulInPlace_basisOf (F : Nat) (c : Ctx) (bits ju : Nat)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ))
    (hu : toN (SExpr.evalF shDefs F c (SExpr.var "u")) = ju)
    (hb1 : 1 ≤ bits) :
    basisOf shDefs F c (mcW0 (SExpr.var "u")) (fun _ => false)
      = modmult_input_F bits ju 0 := by
  show writeBits (Band.wires shDefs F c mcU) (toN (SExpr.evalF shDefs F c (SExpr.var "u")))
        ((Band.wires shDefs F c mcEven).foldl (fun g q => setAt g q false)
          ((Band.wires shDefs F c mcOdd).foldl (fun g q => setAt g q false)
            ((Band.wires shDefs F c (Band.one Space.q (SExpr.lit 2))).foldl
              (fun g q => setAt g q false)
              ((Band.wires shDefs F c (Band.one Space.q (SExpr.lit 1))).foldl
                (fun g q => setAt g q false)
                ((Band.wires shDefs F c (Band.one Space.q (SExpr.lit 0))).foldl
                  (fun g q => setAt g q false) (fun _ => false)))))) = _
  rw [wires_mc_u shDefs F c bits hn, wires_mc_even shDefs F c bits hn hb1,
      wires_mc_odd shDefs F c bits hn hb1,
      wires_one_q shDefs F c _ 0 (evalF_lit_any _ _ _ _),
      wires_one_q shDefs F c _ 1 (evalF_lit_any _ _ _ _),
      wires_one_q shDefs F c _ 2 (evalF_lit_any _ _ _ _), hu]
  have hz : ([(2:Nat)].foldl (fun g q => setAt g q false)
      ([(1:Nat)].foldl (fun g q => setAt g q false)
        ([(0:Nat)].foldl (fun g q => setAt g q false) (fun _ => false))))
      = (fun _ : Nat => false) := by funext x; simp [setAt]
  rw [hz]
  funext q
  show _ = modmult_input_F bits ju 0 q
  have hOoff : ∀ (G : BasisFn) x, (∀ i, i < bits → x ≠ 3 + 2*i) →
      (strideWires 3 2 bits).foldl (fun g q => setAt g q false) G x = G x := by
    intro G x hx
    exact foldl_setAtC_notMem false _ _ x (by
      intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact (hx i (List.mem_range.mp hi)).symm)
  have hEoff : ∀ (G : BasisFn) x, (∀ i, i < bits → x ≠ 4 + 2*i) →
      (strideWires 4 2 bits).foldl (fun g q => setAt g q false) G x = G x := by
    intro G x hx
    exact foldl_setAtC_notMem false _ _ x (by
      intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact (hx i (List.mem_range.mp hi)).symm)
  rcases input_F_cases 2 bits q with h | h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
  · rw [writeBits_stride_off (2*bits+3) 1 ju bits _ q (by intro i hi; omega),
        hEoff _ q (by intro i hi; omega), hOoff _ q (by intro i hi; omega),
        mmI_lt2 bits ju 0 q h]
  · rw [h, writeBits_stride_off (2*bits+3) 1 ju bits _ 2 (by intro i hi; omega),
        hEoff _ 2 (by intro i hi; omega), hOoff _ 2 (by intro i hi; omega),
        mmI_carry bits ju 0]
  · have he : 2 + 2*j + 1 = 3 + 2*j := by omega
    rw [he, writeBits_stride_off (2*bits+3) 1 ju bits _ (3+2*j) (by intro i hi; omega),
        hEoff _ (3+2*j) (by intro i hi; omega),
        foldl_setAtBit_mem false (strideWires 3 2 bits) _ (3+2*j)
          (show (3 + 2*j) ∈ strideWires 3 2 bits from
            List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩),
        mmI_odd bits ju 0 j hj]
    simp
  · have he : 2 + 2*j + 2 = 4 + 2*j := by omega
    rw [he, writeBits_stride_off (2*bits+3) 1 ju bits _ (4+2*j) (by intro i hi; omega),
        foldl_setAtBit_mem false (strideWires 4 2 bits) _ (4+2*j)
          (show (4 + 2*j) ∈ strideWires 4 2 bits from
            List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩),
        mmI_even bits ju 0 j hj]
  · by_cases hlt : q < 3*bits+3
    · obtain ⟨j, hj, rfl⟩ : ∃ j, j < bits ∧ q = (2*bits+3) + 1*j :=
        ⟨q - (2*bits+3), by omega, by omega⟩
      rw [writeBits_stride_at (2*bits+3) 1 ju (by omega) bits _ j hj, mmI_u bits ju 0 j hj]
    · rw [writeBits_stride_off (2*bits+3) 1 ju bits _ q (by intro i hi; omega),
          hEoff _ q (by intro i hi; omega), hOoff _ q (by intro i hi; omega)]
      show false = _
      show _ = (if q < 2 + 2*bits + 1 then _ else if q < 2 + 2*bits + 1 + bits then _ else _)
      rw [if_neg (by omega), if_neg (by omega)]

set_option maxHeartbeats 4000000 in
theorem modMulInPlace_correct (F : Nat) (c : Ctx) (dim bits N a ainv : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1) (hdim : 3*bits+3 ≤ dim) :
    specTriple shModMulInPlaceReq shDefs F c dim
      (gateCom dim (modmult_inplace_candidate bits N a ainv)) := by
  refine specTriple_of_gate_transplant shModMulInPlaceReq shDefs F c dim
    (modmult_inplace_candidate bits N a ainv) _ _
    (fun c' => modmult_input_F bits (toN (SExpr.evalF shDefs F c' (.var "u"))) 0)
    rfl modMulInPlace_ensures rfl rfl
    (modmult_inplace_candidate_wellTyped_tight bits N a ainv dim hb1 hdim) ?_
  rw [modMulInPlace_binders]
  intro ju hju
  set cc := c.withVar "u" ((ju : Nat) : ℂ) with hccx
  have hn : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hN : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "N") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  have ha : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "a") = (a : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hac)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjuN : ju < N := by
    rwa [valN_toN (valN_var _ _ _ _ N (by simpa [Ctx.lookupVar] using hNc))] at hju
  have hens : toN (SExpr.evalF shDefs F cc
      (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))) = (a * ju) % N :=
    valN_toN (valN_mod _ _ _ _ _ (a*ju) N
      (evalF_mul_nat _ _ _ _ _ a ju (ha _) (hu _)) (hN _) hN0)
  refine ⟨?_, ?_⟩
  · simp only [valN_toN (hu _)]
    exact modMulInPlace_basisOf F cc bits ju (hn _) (valN_toN (hu _)) hb1
  · intro p hp
    simp only [valN_toN (hu _)]
    rw [modmult_inplace_candidate_state_eq bits N a ainv ju hb1 hN0 (by omega) h2N hle hjuN hinv]
    exact mcCells0 F cc dim bits ((a*ju) % N) _ (hn _) hens hb1 hdim p hp

theorem modMulInPlace_meets_its_spec (F : Nat) (c : Ctx) (dim bits N a ainv : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1) (hdim : 3*bits+3 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+24) env
            (Circ.call "modMulInPlace"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shModMulInPlaceReq shDefs F c dim Cm := by
  rw [modMulInPlace_lower_G] at hC2
  cases hC2
  exact modMulInPlace_correct F c dim bits N a ainv hnc hNc hac
    hb1 hN0 h2N hle hinv hdim

/-- ANTI-VACUITY at a real setting, `hC` from the corpus's OWN lowering. -/
theorem modMulInPlace_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((3 : Nat) : ℂ)) (hNc : c.lookupVar "N" = ((3 : Nat) : ℂ))
    (hac : c.lookupVar "a" = ((1 : Nat) : ℂ)) :
    specTriple shModMulInPlaceReq shDefs F c 15
      (gateCom 15 (modmult_inplace_candidate 3 3 1 1)) :=
  modMulInPlace_meets_its_spec F c 15 3 3 1 1 hnc hNc hac
    (by omega) (by omega) (by norm_num) (by omega) (by norm_num) (by omega)
    0 [] [] _ (modMulInPlace_lower_G 15 3 3 1 1 0 [] [])

end FormalRV.QParamSpec.CorpusShor
