import FormalRV.Examples.Lookup.SegCohAssemble

/-!
# The segment-coherent lookup row at a general separated layout

This module proves `SegCohAssemble.lkSeg_row_at_a_general_separated_layout`
(`lkSeg_row_at_a_general_separated_layout_holds`): the `unaryQROMSegCoh` row of `Lookup.prog` holds at any
separated layout with `posStride = 1`, generic in the depth, the word width, the four band bases, the
control wire, the table offsets, the record base, the dimension and a Nat-valued table, against the real
lowering. It works in the general context `gCtx`, proves the record-band inclusion `RecBandSubRest` from
the separation hypotheses (`recBandSubRest_of_separated`), runs the depth-`d` channel (`g_segChanG_run`) and
discharges the residual (`gResidual_holds`). The packed-layout rows and the `d = 2` row follow from it
(`packed_row_via_general_layout`, `unaryQROMSegCoh_row_at_d2_via_general_layout`), it is instantiated at a
gapped layout with a non-constant table (`row_at_a_gapped_layout_and_a_nonconstant_table`), and
`all_three_rows_at_a_general_separated_layout` gives all three `Lookup.prog` rows, the `lookup` row at
`base = tOff = 0`.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.Examples.Lookup.SegCohGenLayout

open FormalRV.Examples.Lookup
open FormalRV.Examples.Lookup.ListDriver FormalRV.QParamSpec.Basis
open FormalRV.Examples.Lookup.ListDriverLane
open FormalRV.Examples.Lookup.SegCohGeneric FormalRV.QParamSpec.Basis
open FormalRV.Examples.Lookup.SegCohNonConst
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohSpecSide
open FormalRV.Examples.Lookup.RealiserGeneric
open FormalRV.Examples.Lookup.SegCohAssemble
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval c_eval_useq c_eval_skip)
open FormalRV.SQIRPort (matrix_eq_of_f_to_vec_action f_to_vec_congr)
open Matrix

/-! ## §1 THE GENERAL CONTEXT — `segCtxGen` at `posStride = 1`, with the block's binders bound -/

/-- the block's own `Ctx` at a general separated layout, `posStride = 1`. -/
noncomputable abbrev gCtx (d W addrB ancB posB sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) : Ctx :=
  segCtxGen d W addrB ancB posB 1 sl ss ct base tOff cb dim tf

/-- …with `∀ y`, `∀ u`, `∀ α` bound — the context `underBinders` hands the body. -/
noncomputable def gCtxAt (d W addrB ancB posB sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ) : Ctx :=
  { ((gCtx d W addrB ancB posB sl ss ct base tOff cb dim tf).withVar "y"
        ((jy:Nat):ℂ)).withVar "u" ((ju:Nat):ℂ) with
      amps := ("α", g)
        :: (((gCtx d W addrB ancB posB sl ss ct base tOff cb dim tf).withVar "y"
              ((jy:Nat):ℂ)).withVar "u" ((ju:Nat):ℂ)).amps }

/-- …and with the `Σ k` binder bound as well. -/
noncomputable def gCK (d W addrB ancB posB sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ) (j : Nat) : Ctx :=
  (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g).withVar "k" ((j:Nat):ℂ)

/-- **CONTROL — THE GENERAL CONTEXT *IS* THE PACKED ONE AT THE PACKED PARAMETERS**, by `rfl`.
    So nothing below is about a lookalike of `segCtxG`. -/
theorem gCtx_is_segCtxG (d W sl ss : Nat) (tf : ℕ → ℂ) :
    gCtx d W 0 d (2*d) sl ss (2*d + W) 0 0 (2*d + W + 1) (2*d + W + 2^d) tf
      = segCtxG d W sl ss tf := rfl

theorem gCtxAt_is_segCtxAtG (d W sl ss : Nat) (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ) :
    gCtxAt d W 0 d (2*d) sl ss (2*d + W) 0 0 (2*d + W + 1) (2*d + W + 2^d) tf jy ju g
      = segCtxAtG d W sl ss tf jy ju g := rfl

theorem gCK_is_cKG (d W sl ss : Nat) (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ) (j : Nat) :
    gCK d W 0 d (2*d) sl ss (2*d + W) 0 0 (2*d + W + 1) (2*d + W + 2^d) tf jy ju g j
      = cKG d W sl ss tf jy ju g j := rfl

section Lookups
variable (d W addrB ancB posB sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
  (jy ju : Nat) (g : ℕ → ℂ) (j : Nat)

theorem g_d : (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupVar "d"
    = ((d:Nat):ℂ) := rfl
theorem g_W : (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupVar "W"
    = ((W:Nat):ℂ) := rfl
theorem g_addrBase :
    (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupVar "addrBase"
      = ((addrB:Nat):ℂ) := rfl
theorem g_ancBase :
    (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupVar "ancBase"
      = ((ancB:Nat):ℂ) := rfl
theorem g_posBase :
    (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupVar "posBase"
      = ((posB:Nat):ℂ) := rfl
theorem g_posStride :
    (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupVar "posStride"
      = ((1:Nat):ℂ) := rfl
theorem g_ctlW : (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupVar "ctlW"
    = ((ct:Nat):ℂ) := rfl
theorem g_base : (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupVar "base"
    = ((base:Nat):ℂ) := rfl
theorem g_tOff : (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupVar "tOff"
    = ((tOff:Nat):ℂ) := rfl
theorem g_y : (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupVar "y"
    = ((jy:Nat):ℂ) := rfl
theorem g_u : (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupVar "u"
    = ((ju:Nat):ℂ) := rfl
theorem g_k : (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupVar "k"
    = ((j:Nat):ℂ) := rfl
theorem g_T : (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupArr "T"
    = tf := rfl
theorem g_alpha : (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j).lookupAmp "α"
    = g := rfl

/-! ### §1a THE FOUR BANDS, AT THE GENERAL LAYOUT -/

theorem g_addr_wires :
    Band.wires lkDefs 64 (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j)
        (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "d")))
      = bandOf addrB d := by
  simp only [Band.wires, SExpr.evalF, g_addrBase, g_d, cast_add, toN_natCast, bandOf]
  simp [q_ne_c]

theorem g_anc_wires :
    Band.wires lkDefs 64 (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j)
        (Band.range .q (.var "ancBase") (.add (.var "ancBase") (.var "d")))
      = bandOf ancB d := by
  simp only [Band.wires, SExpr.evalF, g_ancBase, g_d, cast_add, toN_natCast, bandOf]
  simp [q_ne_c]

theorem g_pos_wires :
    Band.wires lkDefs 64 (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j)
        SegCohD2Run.posBand
      = bandOf posB W := by
  simp only [SegCohD2Run.posBand, Band.wires, SExpr.evalF, g_posBase, g_posStride, g_W,
    cast_mul, cast_add, toN_natCast, bandOf]
  simp [q_ne_c]

theorem g_ctl_wires :
    Band.wires lkDefs 64 (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j)
        (Band.one .q (.var "ctlW"))
      = bandOf ct 1 := by
  simp only [Band.wires, SExpr.evalF, g_ctlW, toN_natCast, bandOf]
  simp [q_ne_c]

end Lookups

#print axioms g_addr_wires
#print axioms g_pos_wires

/-! ## §2 THE WIRES THE `ensures` NAMES, AND TARGET A'S HYPOTHESIS

At `posStride = 1` the four bands are contiguous but NOT adjacent at a general layout, so
`restWires = recBand cb d` is FALSE (the gaps between the bands are unnamed too).  What the
driver needs is only the INCLUSION `recBand cb d ⊆ restWires …`, which §2b proves. -/

section Wires
variable (d W addrB ancB posB sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
  (jy ju : Nat) (g : ℕ → ℂ)

/-- `wrapW` is `((addr ⊗ pos) ⊗ anc) ⊗ ctl`, so the wires append in THAT order. -/
theorem g_wrapW_wires (e : SExpr) (j : Nat) :
    Writer.wires lkDefs 64 (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j)
        (SegCohD2Run.wrapW e)
      = ((bandOf addrB d ++ bandOf posB W) ++ bandOf ancB d) ++ bandOf ct 1 := by
  simp only [SegCohD2Run.wrapW, Writer.wires, g_addr_wires, g_pos_wires, g_anc_wires, g_ctl_wires]

theorem g_segKet_wires_unfold :
    Ket.wires lkDefs 64 (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) lkSegKet
      = (List.range (2 ^ d)).flatMap
          (fun t => Writer.wires lkDefs 64
            (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g t)
            SegCohD2Run.postW) := by
  have hd : toN (SExpr.evalF lkDefs 64
      (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g)
      ((SExpr.lit 2).pow (SExpr.var "d"))) = 2 ^ d := by
    simp only [SExpr.evalF,
      show (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g).lookupVar "d"
        = ((d:Nat):ℂ) from rfl]
    exact toN_pow2 d
  rw [SegCohD2Run.postKet_pin, ketWires_sumSmulW, hd]
  rfl

/-- every wire the `ensures` names is `≤ ctlW`.  ONLY this direction is true at a general
    layout — the converse fails on the gaps between the bands. -/
theorem g_segKet_mem_imp (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + W ≤ ct)
    (w : Nat)
    (hw : w ∈ Ket.wires lkDefs 64
      (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) lkSegKet) :
    w ≤ ct := by
  rw [g_segKet_wires_unfold, List.mem_flatMap] at hw
  obtain ⟨t, -, hw⟩ := hw
  rw [SegCohD2Run.postW, g_wrapW_wires] at hw
  simp only [List.mem_append, mem_bandOf] at hw
  rcases hw with ((h | h) | h) | h <;> omega

end Wires

/-! ### §2a TARGET A'S LEMMA, IN ITS INCLUSION FORM, AS A SELF-CONTAINED `Prop` -/

/-- **THE ASSUMED PIECE.**  `FormalRV.QParamSpec.Basis.satisfiesKetStab_of_branches`'s `hsub` is a MEMBERSHIP
    condition, not the equality `restWires … = recBand cb d`, so this — not the equality — is what
    the row needs.  §2b proves it outright from the separation hypotheses; it is kept as a named
    `def` so that a Target A lemma can be substituted for §2b by name. -/
def RecBandSubRest (d W addrB ancB posB sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ) : Prop :=
  ∀ (jy ju : Nat) (g : ℕ → ℂ) (w : Nat), w ∈ recBand cb d →
    w ∈ restWires dim (Ket.wires lkDefs 64
      (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) lkSegKet)

/-! ### §2b …AND IT HOLDS -/

/-- **THE RECORD BAND IS DISJOINT FROM EVERY NAMED BAND, AT EVERY SEPARATED LAYOUT.**
    The record band starts at `cb > ctlW`, and §2 shows every named wire is `≤ ctlW`. -/
theorem recBandSubRest_of_separated (d W addrB ancB posB sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1) :
    RecBandSubRest d W addrB ancB posB sl ss ct base tOff cb dim tf := by
  intro jy ju g w hw
  have hb := recBand_bounds cb d w hw
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  rw [restWires, List.mem_filter]
  refine ⟨List.mem_range.mpr (by omega), decide_eq_true (fun hm => ?_)⟩
  have := g_segKet_mem_imp d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g
    haa hap hpc w hm
  omega

#print axioms g_segKet_mem_imp
#print axioms recBandSubRest_of_separated

/-! ## §3 THE BASIS ASSIGNMENT A `wrapW e` WRITES, AT THE GENERAL LAYOUT

the four writes are applied in the order `addr`, `pos`, `anc`, `ctl` — LATER WINS — so the
definition below is written in PRIORITY order and needs no separation hypothesis to be the
assignment the writer really produces. -/

/-- address `av` on `[addrB, addrB+d)`, word `pv` on `[posB, posB+W)`, ancillas `|0⟩` on
    `[ancB, ancB+d)`, control `cv` on the single wire `ct`, everything else `|0⟩`. -/
def gBasisAt (d W addrB ancB posB ct av pv cv : Nat) : BasisFn := fun i =>
  if i = ct then Nat.testBit cv 0
  else if ancB ≤ i ∧ i < ancB + d then false
  else if posB ≤ i ∧ i < posB + W then Nat.testBit pv (i - posB)
  else if addrB ≤ i ∧ i < addrB + d then Nat.testBit av (i - addrB)
  else false

section Basis
variable (d W addrB ancB posB sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
  (jy ju : Nat) (g : ℕ → ℂ) (j : Nat)

theorem g_wrapW_basis (e : SExpr) (i : Nat) :
    basisOf lkDefs 64 (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j)
        (SegCohD2Run.wrapW e) (fun _ => false) i
      = gBasisAt d W addrB ancB posB ct j
          (toN (SExpr.evalF lkDefs 64
            (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j) e)) ju i := by
  have hkv : toN (SExpr.evalF lkDefs 64
      (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j) (SExpr.var "k")) = j := by
    simp only [SExpr.evalF, g_k]; exact toN_natCast j
  have huv : toN (SExpr.evalF lkDefs 64
      (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j) (SExpr.var "u")) = ju := by
    simp only [SExpr.evalF, g_u]; exact toN_natCast ju
  simp only [SegCohD2Run.wrapW, basisOf, g_addr_wires, g_pos_wires, g_anc_wires, g_ctl_wires,
    hkv, huv]
  by_cases hct : i = ct
  · subst hct
    rw [writeBits_bandOf_hit' i 1 ju i ⟨by omega, by omega⟩]
    simp [gBasisAt]
  · rw [writeBits_bandOf_miss ct 1 ju i _ (by omega)]
    by_cases hanc : ancB ≤ i ∧ i < ancB + d
    · rw [foldConst_mem false (bandOf ancB d) _ i ((mem_bandOf ancB d i).mpr hanc)]
      simp only [gBasisAt, if_neg hct, if_pos hanc]
    · rw [foldConst_notMem false (bandOf ancB d) _ i
        (fun hm => hanc ((mem_bandOf ancB d i).mp hm))]
      by_cases hpos : posB ≤ i ∧ i < posB + W
      · rw [writeBits_bandOf_hit' posB W _ i hpos]
        simp only [gBasisAt, if_neg hct, if_neg hanc, if_pos hpos]
      · rw [writeBits_bandOf_miss posB W _ i _ hpos]
        by_cases hadr : addrB ≤ i ∧ i < addrB + d
        · rw [writeBits_bandOf_hit' addrB d j i hadr]
          simp only [gBasisAt, if_neg hct, if_neg hanc, if_neg hpos, if_pos hadr]
        · rw [writeBits_bandOf_miss addrB d j i _ hadr]
          simp only [gBasisAt, if_neg hct, if_neg hanc, if_neg hpos, if_neg hadr]

end Basis

#print axioms g_wrapW_basis

/-! ### §3a THE BAND READS OF `gBasisAt`, UNDER THE SEPARATION HYPOTHESES -/

theorem gBasisAt_ctl (d W addrB ancB posB ct av pv cv : Nat) :
    gBasisAt d W addrB ancB posB ct av pv cv ct = Nat.testBit cv 0 := by
  unfold gBasisAt; rw [if_pos rfl]

theorem gBasisAt_pos (d W addrB ancB posB ct av pv cv i : Nat)
    (hap : ancB + d ≤ posB) (hpc : posB + W ≤ ct) (h : posB ≤ i ∧ i < posB + W) :
    gBasisAt d W addrB ancB posB ct av pv cv i = Nat.testBit pv (i - posB) := by
  unfold gBasisAt
  rw [if_neg (by omega), if_neg (by omega), if_pos h]

theorem gBasisAt_addr (d W addrB ancB posB ct av pv cv i : Nat)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + W ≤ ct) (hi : i < d) :
    gBasisAt d W addrB ancB posB ct av pv cv (addrB + i) = Nat.testBit av i := by
  unfold gBasisAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

theorem gBasisAt_off_pos (d W addrB ancB posB ct av pv pv' cv i : Nat)
    (h : ¬(posB ≤ i ∧ i < posB + W)) :
    gBasisAt d W addrB ancB posB ct av pv cv i = gBasisAt d W addrB ancB posB ct av pv' cv i := by
  unfold gBasisAt
  by_cases h1 : i = ct
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : ancB ≤ i ∧ i < ancB + d
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, if_neg h, if_neg h]

theorem gBasisAt_eq_false (d W addrB ancB posB ct av pv cv i : Nat)
    (h1 : i ≠ ct) (h2 : ¬(posB ≤ i ∧ i < posB + W)) (h3 : ¬(addrB ≤ i ∧ i < addrB + d)) :
    gBasisAt d W addrB ancB posB ct av pv cv i = false := by
  unfold gBasisAt
  rw [if_neg h1]
  by_cases ha : ancB ≤ i ∧ i < ancB + d
  · rw [if_pos ha]
  · rw [if_neg ha, if_neg h2, if_neg h3]

/-! ## §4 THE SPEC STATES, AT THE GENERAL LAYOUT AND AN ARBITRARY Nat-VALUED TABLE

The table index is `T[tOff + base + k]`, NOT `T[k]`: at the packed point `tOff = base = 0`
collapses it, and every statement below keeps the offset. -/

section Assembly
variable (d W addrB ancB posB sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ) (tv : ℕ → ℕ)
  (jy ju : Nat) (g : ℕ → ℂ)

theorem g_nK :
    toN (SExpr.evalF lkDefs 64
      (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g)
      ((SExpr.lit 2).pow (SExpr.var "d"))) = 2 ^ d := by
  simp only [SExpr.evalF,
    show (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g).lookupVar "d"
      = ((d:Nat):ℂ) from rfl]
  exact toN_pow2 d

theorem g_alphaCoef (j : Nat) :
    SExpr.evalF lkDefs 64 (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j)
      (SExpr.amp "α" (.var "k")) = g j := by
  simp only [SExpr.evalF, g_k, toN_natCast, g_alpha]

theorem g_yE_val (j : Nat) :
    toN (SExpr.evalF lkDefs 64
      (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j) (SExpr.var "y")) = jy := by
  simp only [SExpr.evalF, g_y]
  exact toN_natCast jy

/-- **`xorLow(W, y, u·T[tOff+base+k])` AT THE GENERAL LAYOUT.**  `W + 2 ≤ 64` is the
    evaluator's FUEL BOUND, exactly as in the packed proof. -/
theorem g_xorE_val (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) (j : Nat) :
    toN (SExpr.evalF lkDefs 64
        (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j) SegCohD2Run.xorE)
      = xorLowN W jy (ju * tv (tOff + base + j)) := by
  have hWv : SExpr.evalF lkDefs 63
      (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j) (SExpr.var "W")
      = ((W:Nat):ℂ) := by simp only [SExpr.evalF, g_W]
  have hyv : SExpr.evalF lkDefs 63
      (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j) (SExpr.var "y")
      = ((jy:Nat):ℂ) := by simp only [SExpr.evalF, g_y]
  have harg : SExpr.evalF lkDefs 63
      (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j)
      (SExpr.mul (.var "u")
        (SExpr.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "k"))))
      = ((ju * tv (tOff + base + j) : Nat):ℂ) := by
    simp only [SExpr.evalF, g_u, g_tOff, g_base, g_k, cast_add, toN_natCast, g_T]
    rw [htf (tOff + base + j), cast_mul]
  have htop : SExpr.evalF lkDefs 64
      (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j) SegCohD2Run.xorE
      = ((xorLowN W jy (ju * tv (tOff + base + j)) : Nat):ℂ) :=
    xorLow_app_of_body W 63 (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j)
      _ _ _ jy (ju * tv (tOff + base + j)) hWv hyv harg
      (fun c2 h1 h2 h3 => xorLow_body W 63 (by omega) c2 jy (ju * tv (tOff + base + j)) h1 h2 h3)
  rw [htop]
  exact toN_natCast _

theorem g_preBasis_eq (j : Nat) :
    basisOf lkDefs 64 (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j)
        SegCohD2Run.preW (fun _ => false)
      = gBasisAt d W addrB ancB posB ct j jy ju :=
  funext (fun i => by rw [SegCohD2Run.preW, g_wrapW_basis, g_yE_val])

theorem g_postBasis_eq (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) (j : Nat) :
    basisOf lkDefs 64 (gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j)
        SegCohD2Run.postW (fun _ => false)
      = gBasisAt d W addrB ancB posB ct j (xorLowN W jy (ju * tv (tOff + base + j))) ju :=
  funext (fun i => by
    rw [SegCohD2Run.postW, g_wrapW_basis,
      g_xorE_val d W addrB ancB posB sl ss ct base tOff cb dim tf tv jy ju g htf hW j])

/-- the `assumes` state, normalised: `Σ_{k<2^d} α(k) · |k⟩|y⟩|0⟩|u⟩`. -/
theorem g_inVec_nf :
    Assertion.toVec lkDefs 64
        (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegPre
      = ((List.range (2^d)).map
          (fun j => g j • f_to_vec dim (gBasisAt d W addrB ancB posB ct j jy ju))).sum := by
  rw [Assertion.toVec, SegCohD2.lkSegPre_ket, SegCohD2Run.preKet_pin,
    FormalRV.QParamSpec.QParamSpec.Meaning.toVec_sumBasis lkDefs 64
      (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim "k" _ "α" _
      SegCohD2Run.preW SegCohD2Run.preW_isBasis (2^d)
      (g_nK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g)]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  rw [show (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g).withVar "k"
      ((j:Nat):ℂ) = gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j from rfl,
    g_alphaCoef, g_preBasis_eq, mul_one]

/-- the `ensures` state, normalised — the pos band carries `xorLow(W, y, u·T[tOff+base+k])`, which
    DEPENDS ON `k`. -/
theorem g_outVec_nf (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) :
    Ket.toVec lkDefs 64
        (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegKet
      = ((List.range (2^d)).map
          (fun j => g j • f_to_vec dim
            (gBasisAt d W addrB ancB posB ct j
              (xorLowN W jy (ju * tv (tOff + base + j))) ju))).sum := by
  rw [SegCohD2Run.postKet_pin,
    FormalRV.QParamSpec.QParamSpec.Meaning.toVec_sumBasis lkDefs 64
      (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim "k" _ "α" _
      SegCohD2Run.postW SegCohD2Run.postW_isBasis (2^d)
      (g_nK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g)]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  rw [show (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g).withVar "k"
      ((j:Nat):ℂ) = gCK d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g j from rfl,
    g_alphaCoef, g_postBasis_eq d W addrB ancB posB sl ss ct base tOff cb dim tf tv jy ju g htf hW,
    mul_one]

/-- **TERM `k` OF THE `ensures` IS TERM `k` OF THE `assumes`, MOVED BY THE FOLD OF `CX`s
    THE BITS OF `T[tOff+base+k]` NAME** — at the general separated layout.
    `u < 2` is LOAD-BEARING: the ctl band is ONE wire. -/
theorem g_segTerm_is_cxFold (hap : ancB + d ≤ posB) (hpc : posB + W ≤ ct) (hcd : ct < dim)
    (hju : ju < 2) (j : Nat) :
    cxFold dim ct posB (tv (tOff + base + j)) W
        * f_to_vec dim (gBasisAt d W addrB ancB posB ct j jy ju)
      = f_to_vec dim (gBasisAt d W addrB ancB posB ct j
          (xorLowN W jy (ju * tv (tOff + base + j))) ju) := by
  rw [cxFold_basis dim ct posB (tv (tOff + base + j)) hcd W (by omega) (by omega)]
  refine f_to_vec_congr _ _ _ (fun i _ => ?_)
  by_cases hin : posB ≤ i ∧ i < posB + W
  · rw [gBasisAt_pos d W addrB ancB posB ct j (xorLowN W jy (ju * tv (tOff + base + j))) ju i
        hap hpc hin,
      gBasisAt_pos d W addrB ancB posB ct j jy ju i hap hpc hin,
      gBasisAt_ctl d W addrB ancB posB ct j jy ju, xorLowN_testBit,
      decide_eq_true (show i - posB < W by omega), Bool.true_and,
      mul_testBit_of_lt_two ju (tv (tOff + base + j)) (i - posB) hju]
    cases hb : Nat.testBit (tv (tOff + base + j)) (i - posB)
    · simp
    · simp [hin.1, hin.2]
  · rw [if_neg (by rintro ⟨h1, _⟩; exact hin h1)]
    exact gBasisAt_off_pos d W addrB ancB posB ct j jy _ ju i hin

/-- **CONJUNCT 2, AT THE GENERAL LAYOUT.** -/
theorem g_outVec_is_dataFold (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64)
    (hap : ancB + d ≤ posB) (hpc : posB + W ≤ ct) (hcd : ct < dim) (hju : ju < 2) :
    Ket.toVec lkDefs 64
        (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegKet
      = ((List.range (2^d)).map
          (fun j => g j • (cxFold dim ct posB (tv (tOff + base + j)) W
            * f_to_vec dim (gBasisAt d W addrB ancB posB ct j jy ju)))).sum := by
  rw [g_outVec_nf d W addrB ancB posB sl ss ct base tOff cb dim tf tv jy ju g htf hW]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  rw [g_segTerm_is_cxFold d W addrB ancB posB ct base tOff dim tv jy ju hap hpc hcd hju j]

/-- **THE `assumes` STATE IS CLEAN OFF THE NAMED BANDS** — at the general layout. -/
theorem g_inVec_supp (w : Nat) (hw : w < dim) (h1 : w ≠ ct)
    (h2 : ¬(posB ≤ w ∧ w < posB + W)) (h3 : ¬(addrB ≤ w ∧ w < addrB + d)) :
    BaseUCom.proj w dim false
        * Assertion.toVec lkDefs 64
            (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegPre
      = Assertion.toVec lkDefs 64
          (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegPre := by
  rw [g_inVec_nf d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g]
  exact proj_false_mapG dim w hw _ _ _
    (fun j _ => gBasisAt_eq_false d W addrB ancB posB ct j jy ju w h1 h2 h3)

end Assembly

#print axioms g_xorE_val
#print axioms g_inVec_nf
#print axioms g_outVec_is_dataFold
#print axioms g_inVec_supp

/-! ## §5 THE CIRCUIT SIDE AT THE GENERAL LAYOUT

NOTHING in `SegCohNonConst.segChan_run_gen`, `RealiserGeneric` or `SegCohAssemble` §3–§5 is
pinned to the packed layout — `segChanG_run_packed` is the only place the packed numerals enter,
and §5b re-runs its 15-hypothesis discharge under the separation hypotheses. -/

section Circuit
variable (d W addrB ancB posB sl ss ct base tOff cb dim : Nat) (tv : ℕ → ℕ)

/-- **THE DEPTH-`d` REALISER MOVES TERM `k` BY *ITS OWN* TABLE ROW `T[tOff+base+k]`** —
    at the general separated layout. -/
theorem g_QopG_term (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + W ≤ ct)
    (hcd : ct < dim) (htgt : ∀ m, m < W → leafTgt posB 1 sl ss m = posB + m)
    (jy ju j : Nat) (hj : j < 2 ^ d) :
    QopG dim W posB 1 sl ss addrB tv d ct (tOff + base)
        * f_to_vec dim (gBasisAt d W addrB ancB posB ct j jy ju)
      = cxFold dim ct posB (tv (tOff + base + j)) W
          * f_to_vec dim (gBasisAt d W addrB ancB posB ct j jy ju) := by
  have hpos : posB + W ≤ dim := by omega
  have hne : ¬(posB ≤ ct ∧ ct < posB + W) := by omega
  have hdisp : wordMap addrB (tableWord posB W tv) d (tOff + base)
        (gBasisAt d W addrB ancB posB ct j jy ju)
      = xorBand posB W (tv (tOff + base + j)) (gBasisAt d W addrB ancB posB ct j jy ju) := by
    rw [wordMap_addrVal addrB (tableWord posB W tv) d (tOff + base)
        (gBasisAt d W addrB ancB posB ct j jy ju),
      addrVal_of_testBit addrB (gBasisAt d W addrB ancB posB ct j jy ju) d j
        (fun i hi => gBasisAt_addr d W addrB ancB posB ct j jy ju i haa hap hpc hi),
      Nat.mod_eq_of_lt hj]
    rfl
  rw [QopG_is_ctlMat dim W posB 1 sl ss addrB tv hpos htgt d ct (tOff + base) hcd hne,
    ← ctlMat_zero_is_cxFold dim ct posB W (tv (tOff + base + j)) hcd hpos hne,
    CtlOp_ctlMat dim ct _ hcd
      (wordMap_local dim addrB (tableWord posB W tv)
        (fun wb => LocalMap_xorBand dim posB W (tv wb)) d (tOff + base)
        (fun i hi => by omega)) (gBasisAt d W addrB ancB posB ct j jy ju),
    CtlOp_ctlMat dim ct _ hcd (LocalMap_xorBand dim posB W (tv (tOff + base + j)))
      (gBasisAt d W addrB ancB posB ct j jy ju), hdisp]

/-- **…SO THE REALISER CARRIES THE WHOLE `assumes` TO THE WHOLE `ensures`**, at the
    general separated layout, a symbolic depth, a symbolic word width and an ARBITRARY table. -/
theorem g_QopG_inVec_is_outVec (tf : ℕ → ℂ)
    (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + W ≤ ct) (hcd : ct < dim)
    (htgt : ∀ m, m < W → leafTgt posB 1 sl ss m = posB + m)
    (jy ju : Nat) (hju : ju < 2) (g : ℕ → ℂ) :
    QopG dim W posB 1 sl ss addrB tv d ct (tOff + base)
        * Assertion.toVec lkDefs 64
            (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegPre
      = Ket.toVec lkDefs 64
          (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegKet := by
  rw [g_inVec_nf d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g, mul_map_sum,
    g_outVec_is_dataFold d W addrB ancB posB sl ss ct base tOff cb dim tf tv jy ju g
      htf hW hap hpc hcd hju]
  refine congrArg List.sum (List.map_congr_left (fun j hj => ?_))
  rw [g_QopG_term d W addrB ancB posB sl ss ct base tOff dim tv haa hap hpc hcd htgt jy ju j
    (List.mem_range.mp hj)]

/-! ### §5b THE DEPTH-`d` RUN, AT THE GENERAL SEPARATED LAYOUT

WHICH OF `segChan_run_gen`'s 15 HYPOTHESES ACTUALLY DEPEND ON THE LAYOUT:
* `hword`, `hleafPure`             — NEITHER.  Both are parametric in `posB` already.
* `hleafXCov`, `hQop`              — only through `posB + W ≤ dim` and `∀ j < d . addrB + j < dim`.
* the six order facts and the four `S`-facts — ALL of them; they ARE the separation, and they are
  exactly what `haa/hap/hpc/hcc/hcd` supply.
* `hanc`, `hrec`                   — about the INPUT STATE, discharged from `g_inVec_supp`. -/
theorem g_segChanG_run
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB 1 sl ss m = posB + m)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hanc : ∀ j, j < d → BaseUCom.proj (ancB + j) dim false * v = v)
    (hrec : ∀ r ∈ recBand cb d, BaseUCom.proj r dim false * v = v) :
    c_eval (segChanG dim addrB ancB (leafFamT dim W posB 1 sl ss tv) d ct cb (tOff + base))
        (v * vᴴ)
      = mix dim (recBand cb d)
          (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ •
            ((QopG dim W posB 1 sl ss addrB tv d ct (tOff + base) * v)
              * (QopG dim W posB 1 sl ss addrB tv d ct (tOff + base) * v)ᴴ)) := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  refine segChan_run_gen (dim := dim) (addrB := addrB) (ancB := ancB)
    (leaf := leafFamT dim W posB 1 sl ss tv)
    (word := tableWord posB W tv)
    (Qop := QopG dim W posB 1 sl ss addrB tv)
    (S := fun w => ¬(posB ≤ w ∧ w < posB + W))
    (fun wb w hw => Blind_tableWord posB W tv wb w hw)
    (fun ct' wb' x => leafComG_pure dim W posB 1 sl ss ct' (tv wb') W x)
    (fun w ct' wb' hw hS hct' hSc hne =>
      XCov_leafComG dim W posB 1 sl ss (by omega) htgt w ct' (tv wb')
        hw hS hct' hSc hne W le_rfl)
    d ct cb (tOff + base) v
    (fun e ct' wb' he _hle hct' hSc =>
      hQopG_holds dim W posB 1 sl ss addrB tv (by omega) htgt d
        (fun j hj => by omega) e ct' wb' he hct' hSc)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun j hj => by omega) (fun j hj => by omega) ?_ hanc hrec
  · intro r hr
    have hb := recBand_bounds cb d r hr
    omega

end Circuit

#print axioms g_QopG_term
#print axioms g_QopG_inVec_is_outVec
#print axioms g_segChanG_run

/-! ## §6 THE ROW AT THE GENERAL SEPARATED LAYOUT -/

theorem g_ybound (d W addrB ancB posB sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ) :
    toN (SExpr.evalF lkDefs 64 (gCtx d W addrB ancB posB sl ss ct base tOff cb dim tf)
      ((SExpr.lit 2).pow (SExpr.var "W"))) = 2 ^ W := by
  simp only [SExpr.evalF,
    show (gCtx d W addrB ancB posB sl ss ct base tOff cb dim tf).lookupVar "W" = ((W:Nat):ℂ)
      from rfl]
  exact toN_pow2 W

theorem g_ubound (d W addrB ancB posB sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ) (jy : Nat) :
    toN (SExpr.evalF lkDefs 64
      ((gCtx d W addrB ancB posB sl ss ct base tOff cb dim tf).withVar "y" ((jy:Nat):ℂ))
      (SExpr.lit 2)) = 2 := by
  simp [SExpr.evalF, toN, toI]

/-- **THE RESIDUAL AT THE GENERAL LAYOUT** — the exact shape of
    `SegCohAssemble.lkSegResidualG`, with every packed numeral replaced by its parameter. -/
noncomputable def gResidual (d W addrB ancB posB sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) (C : BaseCom dim) : Prop :=
  ∀ jy < 2 ^ W, ∀ ju < 2, ∀ g : ℕ → ℂ,
    c_eval C (Assertion.toVec lkDefs 64
          (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegPre
        * (Assertion.toVec lkDefs 64
            (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegPre)ᴴ)
      = branchSum dim (allMasks (recBand cb d))
          (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ •
            (Ket.toVec lkDefs 64
                (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegKet
              * (Ket.toVec lkDefs 64
                  (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g)
                  dim lkSegKet)ᴴ))

/-- **THE RESIDUAL CLOSES THE ROW** — and THIS is where Target A's lemma is consumed, in
    its INCLUSION form: `satisfiesKetStab_of_branches`'s `hsub` is a membership condition, so
    `recBand cb d ⊆ restWires …` suffices and the EQUALITY (false at a gapped layout) is never
    needed.  the two binder bounds `jy < 2^W` and `ju < 2` are KEPT. -/
theorem g_row_of_residual (d W addrB ancB posB sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
    (C : BaseCom dim)
    (hsub : RecBandSubRest d W addrB ancB posB sl ss ct base tOff cb dim tf)
    (h : gResidual d W addrB ancB posB sl ss ct base tOff cb dim tf C) :
    specTriple lkSegReq lkDefs 64 (gCtx d W addrB ancB posB sl ss ct base tOff cb dim tf)
      dim C := by
  intro jy hjy ju hju g
  rw [g_ybound d W addrB ancB posB sl ss ct base tOff cb dim tf] at hjy
  rw [g_ubound d W addrB ancB posB sl ss ct base tOff cb dim tf jy] at hju
  have hne : ((2:ℂ) ^ (2 ^ d - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  refine satisfiesKetStab_of_branches lkDefs 64
    (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegKet
    (allMasks (recBand cb d)) _ _ ?_ (h jy hjy ju hju g) ?_
  · exact fun m hm w hw => hsub jy ju g w (allMasks_sub _ m hm w hw)
  · rw [allMasks_length, recBand_length]
    have hc : ((2 ^ (2 ^ d - 1) : ℕ) : ℂ) = (2:ℂ) ^ (2 ^ d - 1) := by push_cast; ring
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc, mul_inv_cancel₀ hne, one_smul]

/-- **AND THE RESIDUAL IS DISCHARGED AT THE GENERAL SEPARATED LAYOUT.** -/
theorem gResidual_holds (d W addrB ancB posB sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) (tv : ℕ → ℕ) (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB 1 sl ss m = posB + m)
    (C : BaseCom dim)
    (hC : ∀ ρ, c_eval C ρ
        = c_eval (segChanG dim addrB ancB (leafFamT dim W posB 1 sl ss tv)
            d ct cb (tOff + base)) ρ) :
    gResidual d W addrB ancB posB sl ss ct base tOff cb dim tf C := by
  intro jy hjy ju hju g
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hanc : ∀ j, j < d → BaseUCom.proj (ancB + j) dim false
        * Assertion.toVec lkDefs 64
            (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegPre
      = Assertion.toVec lkDefs 64
          (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegPre :=
    fun j hj => g_inVec_supp d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g
      (ancB + j) (by omega) (by omega) (by omega) (by omega)
  have hrec : ∀ r ∈ recBand cb d, BaseUCom.proj r dim false
        * Assertion.toVec lkDefs 64
            (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegPre
      = Assertion.toVec lkDefs 64
          (gCtxAt d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g) dim lkSegPre := by
    intro r hr
    have hb := recBand_bounds cb d r hr
    exact g_inVec_supp d W addrB ancB posB sl ss ct base tOff cb dim tf jy ju g r
      (by omega) (by omega) (by omega) (by omega)
  rw [hC, g_segChanG_run d W addrB ancB posB sl ss ct base tOff cb dim tv
      haa hap hpc hcc hcd htgt _ hanc hrec,
    g_QopG_inVec_is_outVec d W addrB ancB posB sl ss ct base tOff cb dim tv tf htf hW
      haa hap hpc (by omega) htgt jy ju hju g]
  rfl

#print axioms g_row_of_residual
#print axioms gResidual_holds

/-! ## §7 **TARGET B — `lkSeg_row_at_a_general_separated_layout`, PROVED.** -/

/-- **THE SEGMENT ROW AT A SEPARATED BUT OTHERWISE ARBITRARY LAYOUT**, generic in the
    depth `d`, the word width `W` (up to the evaluator's fuel), the FOUR band bases, the control
    wire, the table offsets, the record base, the dimension, and an ARBITRARY Nat-valued table —
    with the channel the REAL lowering of `Lookup.prog`'s own body.

    still at `posStride = 1`: at `posStride > 1` the `ensures` leaves unnamed GAPS *inside* the
    position band, and `Band.wires` no longer names `[posB, posB+W)`, so the statement itself
    changes.  That is `SegCohAssemble` §10's own caveat and this file does not lift it. -/
theorem lkSeg_row_at_a_general_separated_layout_holds :
    SegCohAssemble.lkSeg_row_at_a_general_separated_layout := by
  intro extra d W addrB ancB posB sl ss ct base tOff cb dim tv tf htf hW _hW1
    haa hap hpc hcc hcd htgt C hC
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  obtain ⟨C', hC', hCe⟩ := segChanG_is_the_lowering_at_generic (aenvOf tv) extra d W addrB ancB
    posB 1 sl ss ct base tOff cb dim
  have hCC : C' = C := Option.some.inj (hC'.symm.trans hC)
  rw [hCC] at hCe
  have hCe' : ∀ ρ, c_eval C ρ
      = c_eval (segChanG dim addrB ancB (leafFamT dim W posB 1 sl ss tv)
          d ct cb (tOff + base)) ρ := hCe
  exact g_row_of_residual d W addrB ancB posB sl ss ct base tOff cb dim tf C
    (recBandSubRest_of_separated d W addrB ancB posB sl ss ct base tOff cb dim tf
      haa hap hpc hcc hcd)
    (gResidual_holds d W addrB ancB posB sl ss ct base tOff cb dim tf tv htf hW
      haa hap hpc hcc hcd htgt C hCe')

#print axioms lkSeg_row_at_a_general_separated_layout_holds

/-! ## §8 THE CONSEQUENCE — THE THREE ROWS BECOME GENERIC

`SegCohAssemble.general_layout_implies_the_packed_rows` is the shipped step from the layout `Prop`
to the packed rows; §8 runs it, so the three `_at_packed_layout` rows are now theorems of the
general result and not a separate development. -/

theorem packed_row_via_general_layout (extra : VarEnv) (d W : Nat) (tf : ℕ → ℂ) (tv : ℕ → ℕ)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hW : W + 2 ≤ 64) (hW1 : 1 ≤ W)
    (C : BaseCom (2*d + W + 2^d))
    (hC : (elabAt lkGadgets (aenvOf tv) (6 * d + 7) (segEnvP extra d W) lkSegBody).toBaseCom
        (aenvOf tv) (2*d + W + 2^d) (segEnvP extra d W) 0 = some C) :
    specTriple lkSegReq lkDefs 64 (segCtxG d W W 0 tf) (2*d + W + 2^d) C :=
  general_layout_implies_the_packed_rows lkSeg_row_at_a_general_separated_layout_holds
    extra d W tf tv htf hW hW1 C hC

/-- **CONTROL — THE GENERAL ROW REPROVES THE SHIPPED `d = 2` POINT, AGAINST THE REAL `lkSegC`.**
    `toBaseCom` is a function, so the `C` it produces at the corpus point IS `SegCohD2.lkSegC`. -/
theorem unaryQROMSegCoh_row_at_d2_via_general_layout :
    specTriple lkSegReq lkDefs 64 ctx2 10 SegCohD2.lkSegC :=
  packed_row_via_general_layout [] 2 2 (fun _ => ((1:Nat):ℂ)) (fun _ => 1) (fun _ => rfl)
    (by norm_num) (by norm_num) SegCohD2.lkSegC SegCohD2.lkSegC_is_the_lowering

/-! ### §8a ANTI-VACUITY — THE WHOLE HYPOTHESIS BUNDLE HAS A MODEL **OFF** THE PACKED POINT

`d = 1`, `W = 2`, `addrBase = 0`, `ancBase = 2`, `posBase = 5`, `posStride = 1`, `segLen = 2`,
`segStride = 0`, `ctlW = 9`, `base = tOff = 3`, `cb = 11`, `dim = 12`, `T = tvNC` (non-constant).
EVERY band is separated by a GAP, `base` and `tOff` are non-zero, and the `∃ C` is satisfied by the
`C` the REAL elaborator produces — so none of the four vacuity flavours applies. -/

/-- the gapped layout is NOT the packed one: `ancBase = 2 ≠ d = 1`, `posBase = 5 ≠ 2d = 2`,
    `ctlW = 9 ≠ 2d+W = 4`, `cb = 11 ≠ 2d+W+1 = 5`, `dim = 12 ≠ 2d+W+2^d = 6`, `tOff = 3 ≠ 0`. -/
theorem the_gapped_layout_is_not_the_packed_one :
    ¬ ((2:Nat) = 1 ∧ (5:Nat) = 2*1 ∧ (9:Nat) = 2*1 + 2 ∧ (11:Nat) = 2*1 + 2 + 1
        ∧ (12:Nat) = 2*1 + 2 + 2^1 ∧ (3:Nat) = 0) := by
  rintro ⟨h, -, -, -, -, -⟩
  exact absurd h (by norm_num)

/-- …and the two table rows the block actually reads there are `T[3+3+0] = 7` and `T[3+3+1] = 8`
    — DIFFERENT, so the run is not a constant-table run in disguise. -/
theorem the_gapped_layout_reads_a_nonconstant_slice :
    tvNC (3 + 3 + 0) ≠ tvNC (3 + 3 + 1) := by decide

/-- **THE ROW, AT THE GAPPED LAYOUT AND THE NON-CONSTANT TABLE, AGAINST THE REAL
    LOWERING** — the `∃ C` is discharged by `segChanG_is_the_lowering_at_generic`, which carries
    NO hypothesis, so vacuity flavour 4 is closed here and not merely asserted. -/
theorem row_at_a_gapped_layout_and_a_nonconstant_table :
    ∃ C : BaseCom 12,
      (elabAt lkGadgets (aenvOf tvNC) (6 * 1 + 7)
          (segEnv [] 1 2 0 2 5 1 2 0 9 3 3 11) lkSegBody).toBaseCom
          (aenvOf tvNC) 12 (segEnv [] 1 2 0 2 5 1 2 0 9 3 3 11) 0 = some C
        ∧ specTriple lkSegReq lkDefs 64
            (segCtxGen 1 2 0 2 5 1 2 0 9 3 3 11 12 tfNC) 12 C := by
  obtain ⟨C, hC, -⟩ :=
    segChanG_is_the_lowering_at_generic (aenvOf tvNC) [] 1 2 0 2 5 1 2 0 9 3 3 11 12
  refine ⟨C, hC, lkSeg_row_at_a_general_separated_layout_holds [] 1 2 0 2 5 2 0 9 3 3 11 12
    tvNC tfNC tfNC_is_tvNC (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ C hC⟩
  intro m hm
  interval_cases m <;> rfl

#print axioms packed_row_via_general_layout
#print axioms unaryQROMSegCoh_row_at_d2_via_general_layout
#print axioms the_gapped_layout_is_not_the_packed_one
#print axioms the_gapped_layout_reads_a_nonconstant_slice
#print axioms row_at_a_gapped_layout_and_a_nonconstant_table

/-! ## §9 ALL THREE `Lookup.prog` ROWS, AT THE GENERAL SEPARATED LAYOUT

`SegToCoh.lkCoh_row_of_lkSeg_row_generic` and `SegToCoh.lookup_row_of_lkSeg_row_generic` are
already generic in `c : Ctx` and `dim`, so the general segment row carries the other two rows with
it — without a second development. -/

/-- **THE THREE ROWS, GENERIC IN THE FOUR BAND BASES, THE CONTROL WIRE, THE RECORD BASE,
    THE DIMENSION, THE DEPTH, THE WORD WIDTH AND THE TABLE.**

THE `lookup` ROW — AND ONLY IT — ADDITIONALLY NEEDS `tOff = base = 0`:
`SegToCoh.lookup_row_of_lkSeg_row_generic` reads those two scalars off the caller's `Ctx` and
demands they be zero, so this statement pins them.  The `unaryQROMSegCoh` and `unaryQROMCoh` rows
carry NO such restriction — `lkSeg_row_at_a_general_separated_layout_holds` is stated at arbitrary
`base`/`tOff`, and `row_at_a_gapped_layout_and_a_nonconstant_table` exhibits it at `tOff=base=3`. -/
theorem all_three_rows_at_a_general_separated_layout
    (extra : VarEnv) (d W addrB ancB posB sl ss ct cb dim : Nat) (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hW : W + 2 ≤ 64) (hW1 : 1 ≤ W)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB 1 sl ss m = posB + m)
    (C : BaseCom dim)
    (hC : (elabAt lkGadgets (aenvOf tv) (6 * d + 7)
        (segEnv extra d W addrB ancB posB 1 sl ss ct 0 0 cb) lkSegBody).toBaseCom
        (aenvOf tv) dim (segEnv extra d W addrB ancB posB 1 sl ss ct 0 0 cb) 0 = some C) :
    specTriple lkSegReq lkDefs 64 (segCtxGen d W addrB ancB posB 1 sl ss ct 0 0 cb dim tf) dim C
      ∧ specTriple lkCohReq lkDefs 64
          (segCtxGen d W addrB ancB posB 1 sl ss ct 0 0 cb dim tf) dim C
      ∧ specTriple lkLookupReq lkDefs 64
          (segCtxGen d W addrB ancB posB 1 sl ss ct 0 0 cb dim tf) dim
          (Com.useq (Com.embedU (BaseUCom.X ct)) C) := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hseg := lkSeg_row_at_a_general_separated_layout_holds extra d W addrB ancB posB sl ss ct
    0 0 cb dim tv tf htf hW hW1 haa hap hpc hcc hcd htgt C hC
  refine ⟨hseg, ?_, ?_⟩
  · exact FormalRV.Examples.Lookup.SegToCoh.lkCoh_row_of_lkSeg_row_generic lkDefs 64 dim
      _ C FormalRV.Examples.Lookup.SegToCoh.lkDefs_u_fresh (by norm_num) hseg
  · exact FormalRV.Examples.Lookup.SegToCoh.lookup_row_of_lkSeg_row_generic lkDefs 64 dim
      ct _ C FormalRV.Examples.Lookup.SegToCoh.lkDefs_u_fresh (by norm_num) (by omega)
      (toN_natCast ct) Nat.cast_zero Nat.cast_zero hseg

#print axioms all_three_rows_at_a_general_separated_layout

end FormalRV.Examples.Lookup.SegCohGenLayout
