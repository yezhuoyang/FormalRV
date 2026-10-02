/-
  scripts/ProbeMeasFrameDemo.lean —
  ★ **THE DEMONSTRATION THAT `QParamSpec/SpecTripleMeasFrame.lean` APPLIES TO A REAL MEASURING
  CALLEE.**  A rule nothing can use is not a rule.

  ⚠ THIS IS A SCRATCH PROBE, NOT A RAIL FILE.  It imports `Audit/GidneyEkera2021/Semantic/
  UnlookPhaseup.lean`, which sits far ABOVE the rail; the rule itself must not, and does not.

  The callee is `ge2021UnlookPhaseup` — the measured half of Gidney–Ekerå's unary-lookup
  uncomputation: per trip a Hadamard on a position wire, a MEASUREMENT into the unit's own record
  band, and an outcome-conditioned masked `CZ` grid.  Three of its five statements measure, which is
  exactly why no `IsPairChannel` rule in `SpecTripleCallFrame.lean` can touch it.

  §1  its loop action is `Frames`-blind above the record base       (feeds every rule below)
  §2  ONE unlookup loop is an `MxStep` over its own record band     (`MxStep`, §4 of the rule file)
  §3  TWO unlookup loops over ADJACENT record bands COMPOSE         (`MxStep.seq`)
  §4  its PARSED ROW is read back as cells through the mixture      (`specTriple_meets_mx`)
  §5  and the same with ALL THREE side conditions discharged from the block's own `requires`
-/
import FormalRV.QParamSpec.SpecTripleMeasFrame
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.UnlookPhaseup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace ProbeMeasFrameDemo

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisMeasChain (MxLC Frames)
open FormalRV.QParamSpec.MeasFrame
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.Gidney2025.PPRelease (actFold Frames_actFold Frames_update_false)
open FormalRV.Framework

/-! ## §1 THE LOOP ACTION IS BLIND AT AND ABOVE THE RECORD BASE -/

theorem demo_Frames_phAct (pos : Nat → Nat) (cb W : Nat) (hpos : ∀ i, i < W → pos i < cb) :
    Frames cb (phAct pos W) := by
  show Frames cb (actFold (fun i f => update f (pos i) false) W)
  exact Frames_actFold W (fun i hi => Frames_update_false cb (pos i) (hpos i hi))

/-! ## §2 ONE UNLOOKUP LOOP IS AN `MxStep`

The channel half is the shipped `MxLC_phLoop`; the cell half says the caller's cells RIDE — every
wire the caller names is one the loop never touches, so `phAct_off` carries them. -/

theorem demo_mxStep_phLoop (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pos : Nat → Nat)
    (ppLow ppHigh nL nH cb W : Nat) (L : List (Nat × Bool))
    (hpos : ∀ i, i < W → pos i < cb) (hposd : ∀ i, i < W → pos i < dim)
    (hcbd : cb + W ≤ dim)
    (hlo : ∀ i, i < nL → ppLow + i < dim) (hhi : ∀ j, j < nH → ppHigh + j < dim)
    (hne : ∀ i, i < nL → ∀ j, j < nH → ppLow + i ≠ ppHigh + j)
    (hride : ∀ p ∈ L, ∀ m, m < W → p.1 ≠ pos m) :
    MxStep dim cb W (phLoop dim msk pos ppLow ppHigh nL nH cb W) (phAct pos W) L L :=
  ⟨MxLC_phLoop dim msk pos ppLow ppHigh nL nH cb W hpos hposd hcbd hlo hhi hne,
   fun f hf p hp => by
     rw [phAct_off pos W f p.1 (fun m hm => hride p hp m hm)]
     exact hf p hp⟩

/-! ## §3 ★★★★★★ TWO MEASURING CALLEES OVER ADJACENT RECORD BANDS COMPOSE

`A` is the unlookup loop of unit 1, writing record slots `[cb, cb+W₁)`; `B` is the unlookup loop of
unit 2, writing `[cb+W₁, cb+W₁+W₂)`.  Neither is a pair channel — each trip MEASURES — and the
composite is an `MxStep` over the joint band `[cb, cb+W₁+W₂)` with the composed bit action.

⚠ THIS IS THE STEP `SpecTripleCallFrame.lean` CANNOT STATE AT ALL. -/

theorem demo_seq_two_unlookups (dim : Nat) (msk1 msk2 : Nat → Nat → Nat → Bool)
    (pos1 pos2 : Nat → Nat) (ppLow ppHigh nL nH cb W1 W2 : Nat) (L : List (Nat × Bool))
    (hpos1 : ∀ i, i < W1 → pos1 i < cb) (hpos2 : ∀ i, i < W2 → pos2 i < cb)
    (hposd1 : ∀ i, i < W1 → pos1 i < dim) (hposd2 : ∀ i, i < W2 → pos2 i < dim)
    (hcbd : cb + (W1 + W2) ≤ dim)
    (hlo : ∀ i, i < nL → ppLow + i < dim) (hhi : ∀ j, j < nH → ppHigh + j < dim)
    (hne : ∀ i, i < nL → ∀ j, j < nH → ppLow + i ≠ ppHigh + j)
    (hride1 : ∀ p ∈ L, ∀ m, m < W1 → p.1 ≠ pos1 m)
    (hride2 : ∀ p ∈ L, ∀ m, m < W2 → p.1 ≠ pos2 m) :
    MxStep dim cb (W1 + W2)
      (Com.useq (phLoop dim msk1 pos1 ppLow ppHigh nL nH cb W1)
        (phLoop dim msk2 pos2 ppLow ppHigh nL nH (cb + W1) W2))
      (fun f => phAct pos2 W2 (phAct pos1 W1 f)) L L := by
  refine MxStep.seq cb cb W1 W2 (W1 + W2) _ _ _ _ L L L (le_refl cb) rfl
    (demo_Frames_phAct pos1 cb W1 hpos1) (demo_Frames_phAct pos2 cb W2 hpos2)
    (demo_mxStep_phLoop dim msk1 pos1 ppLow ppHigh nL nH cb W1 L hpos1 hposd1 (by omega)
      hlo hhi hne hride1)
    (demo_mxStep_phLoop dim msk2 pos2 ppLow ppHigh nL nH (cb + W1) W2 L
      (fun i hi => by have := hpos2 i hi; omega) hposd2 (by omega) hlo hhi hne hride2)

/-! ## §4 ★★★★★★ THE PARSED ROW OF A MEASURING CALLEE, READ BACK AS CELLS

`ge2021UnlookPhaseup_correct` is the `specTriple` of the PARSED `spec ge2021UnlookPhaseup` block.
`CallFrame.specTriple_meets` cannot open it — it needs `hpair.pure`, and this callee's output is a
mixture.  `specTriple_meets_mx` opens it through the callee's own `MxLC` and §3's converse. -/

theorem demo_meets_mx_of_the_parsed_row
    (F : Nat) (c : Ctx) (dim : Nat)
    (Wv pb ps sl ss kL kH pl ph cb : Nat) (msk : Nat → Nat → Nat → Bool)
    (hslpos : 0 < sl)
    (hposcb : ∀ m, m < Wv → posOf pb ps sl ss m < cb)
    (hposL : ∀ m, m < Wv → ∀ S, S < 2 ^ kL → posOf pb ps sl ss m ≠ pl + S)
    (hposH : ∀ m, m < Wv → ∀ S, S < 2 ^ kH → posOf pb ps sl ss m ≠ ph + S)
    (hsep : pl + 2 ^ kL ≤ ph) (hdim : ph + 2 ^ kH ≤ dim) (hcb : ph + 2 ^ kH ≤ cb)
    (hcbd : cb + Wv ≤ dim)
    (hW : c.lookupVar "W" = (Wv : ℂ))
    (hpb : c.lookupVar "posBase" = (pb : ℂ)) (hps : c.lookupVar "posStride" = (ps : ℂ))
    (hsl : c.lookupVar "segLen" = (sl : ℂ)) (hss : c.lookupVar "segStride" = (ss : ℂ))
    (hkL : c.lookupVar "kL" = (kL : ℂ)) (hkH : c.lookupVar "kH" = (kH : ℂ))
    (hpl : c.lookupVar "ppLow" = (pl : ℂ)) (hph : c.lookupVar "ppHigh" = (ph : ℂ)) :
    underBinders geDefs (F + 2) geUppReq.binders c (fun cc =>
      (∀ p ∈ writerCells geDefs (F + 2) cc uppPost, p.1 < dim) →
      (∀ p ∈ writerCells geDefs (F + 2) cc uppPost, ∀ i, i < Wv → p.1 ≠ cb + i) →
      (∀ i, i < Wv → basisOf geDefs (F + 2) cc uppPre (fun _ => false) (cb + i) = false) →
      ∀ p ∈ writerCells geDefs (F + 2) cc uppPost,
        phAct (posOf pb ps sl ss) Wv
          (basisOf geDefs (F + 2) cc uppPre (fun _ => false)) p.1 = p.2) := by
  -- ⚠ `omega` DOES NOT SUPPLY `0 < 2 ^ k` BY ITSELF — it treats `2 ^ kL` / `2 ^ kH` as opaque
  --   atoms and does not even add their NONNEGATIVITY, so every band inequality below fails
  --   without these two lines.  (`ge2021UnlookPhaseup_correct` opens with the same pair.)
  have hp2L : (0 : Nat) < 2 ^ kL := Nat.two_pow_pos kL
  have hp2H : (0 : Nat) < 2 ^ kH := Nat.two_pow_pos kH
  have hposd : ∀ m, m < Wv → posOf pb ps sl ss m < dim := fun m hm => by
    have := hposcb m hm; omega
  have hlo : ∀ j, j < 2 ^ kL → pl + j < dim := fun j hj => by omega
  have hhi : ∀ j, j < 2 ^ kH → ph + j < dim := fun j hj => by omega
  have hnexy : ∀ j, j < 2 ^ kL → ∀ k, k < 2 ^ kH → pl + j ≠ ph + k := fun j hj k hk => by omega
  exact specTriple_meets_mx cb Wv upp_assumes rfl rfl upp_ensures rfl rfl
    (MxLC_phLoop dim msk (posOf pb ps sl ss) pl ph (2 ^ kL) (2 ^ kH) cb Wv
      hposcb hposd hcbd hlo hhi hnexy)
    (ge2021UnlookPhaseup_correct F c dim Wv pb ps sl ss kL kH pl ph cb msk hslpos hposcb
      hposL hposH hsep hdim hcb hcbd hW hpb hps hsl hss hkL hkH hpl hph)

/-! ## §5 ★★★★★★ THE SAME, WITH THE THREE SIDE CONDITIONS DISCHARGED

§4 is a real instantiation, but its conclusion is guarded by three hypotheses about the parsed
`ensures` cells.  Here they are all discharged from the block's OWN `requires` conjuncts, so the
result is an unconditional statement: **the cells of the parsed `ensures` of a MEASURING gadget are
met by the core of the mixture its row produces.**  Nothing in it mentions a projector, a trace or a
band — the caller gets exactly the shape `CellStep.ofCall` consumes as `hpostW`. -/

theorem demo_meets_mx_discharged
    (F : Nat) (c : Ctx) (dim : Nat)
    (Wv pb ps sl ss kL kH pl ph cb : Nat) (msk : Nat → Nat → Nat → Bool)
    (hslpos : 0 < sl)
    (hposcb : ∀ m, m < Wv → posOf pb ps sl ss m < cb)
    (hposL : ∀ m, m < Wv → ∀ S, S < 2 ^ kL → posOf pb ps sl ss m ≠ pl + S)
    (hposH : ∀ m, m < Wv → ∀ S, S < 2 ^ kH → posOf pb ps sl ss m ≠ ph + S)
    (hsep : pl + 2 ^ kL ≤ ph) (hdim : ph + 2 ^ kH ≤ dim) (hcb : ph + 2 ^ kH ≤ cb)
    (hcbd : cb + Wv ≤ dim)
    (hW : c.lookupVar "W" = (Wv : ℂ))
    (hpb : c.lookupVar "posBase" = (pb : ℂ)) (hps : c.lookupVar "posStride" = (ps : ℂ))
    (hsl : c.lookupVar "segLen" = (sl : ℂ)) (hss : c.lookupVar "segStride" = (ss : ℂ))
    (hkL : c.lookupVar "kL" = (kL : ℂ)) (hkH : c.lookupVar "kH" = (kH : ℂ))
    (hpl : c.lookupVar "ppLow" = (pl : ℂ)) (hph : c.lookupVar "ppHigh" = (ph : ℂ)) :
    underBinders geDefs (F + 2) geUppReq.binders c (fun cc =>
      ∀ p ∈ writerCells geDefs (F + 2) cc uppPost,
        phAct (posOf pb ps sl ss) Wv
          (basisOf geDefs (F + 2) cc uppPre (fun _ => false)) p.1 = p.2) := by
  have hp2L : (0 : Nat) < 2 ^ kL := Nat.two_pow_pos kL
  have hp2H : (0 : Nat) < 2 ^ kH := Nat.two_pow_pos kH
  have hrow := demo_meets_mx_of_the_parsed_row F c dim Wv pb ps sl ss kL kH pl ph cb msk
    hslpos hposcb hposL hposH hsep hdim hcb hcbd hW hpb hps hsl hss hkL hkH hpl hph
  rw [upp_binders] at hrow ⊢
  intro bv hbv uv huv vv hvv iv hiv
  have h := hrow bv hbv uv huv vv hvv iv hiv
  set c4 : Ctx := ((((c.withVar "b" ((bv : Nat) : ℂ)).withVar "u" ((uv : Nat) : ℂ)).withVar
    "v" ((vv : Nat) : ℂ)).withVar "i" ((iv : Nat) : ℂ)) with hc4
  have hiv2 : iv < Wv := by
    have hx : toN (SExpr.evalF geDefs (F + 2)
        (((c.withVar "b" ((bv : Nat) : ℂ)).withVar "u" ((uv : Nat) : ℂ)).withVar
          "v" ((vv : Nat) : ℂ)) (SExpr.var "W")) = Wv :=
      valN_toN (valN_var geDefs (F + 2) _ "W" Wv (by rw [← hW]; rfl))
    rwa [hx] at hiv
  have hpbx : c4.lookupVar "posBase" = (pb : ℂ) := by rw [hc4, ← hpb]; rfl
  have hpsx : c4.lookupVar "posStride" = (ps : ℂ) := by rw [hc4, ← hps]; rfl
  have hslx : c4.lookupVar "segLen" = (sl : ℂ) := by rw [hc4, ← hsl]; rfl
  have hssx : c4.lookupVar "segStride" = (ss : ℂ) := by rw [hc4, ← hss]; rfl
  have hkLx : c4.lookupVar "kL" = (kL : ℂ) := by rw [hc4, ← hkL]; rfl
  have hkHx : c4.lookupVar "kH" = (kH : ℂ) := by rw [hc4, ← hkH]; rfl
  have hplx : c4.lookupVar "ppLow" = (pl : ℂ) := by rw [hc4, ← hpl]; rfl
  have hphx : c4.lookupVar "ppHigh" = (ph : ℂ) := by rw [hc4, ← hph]; rfl
  have hix : c4.lookupVar "i" = ((iv : Nat) : ℂ) := by rw [hc4]; rfl
  have hux : c4.lookupVar "u" = ((uv : Nat) : ℂ) := by rw [hc4]; rfl
  have hvx : c4.lookupVar "v" = ((vv : Nat) : ℂ) := by rw [hc4]; rfl
  have hbx : c4.lookupVar "b" = ((bv : Nat) : ℂ) := by rw [hc4]; rfl
  have hposv : SExpr.evalF geDefs (F + 2) c4 uppPosE
      = ((posOf pb ps sl ss iv : Nat) : ℂ) :=
    posWire_value (F + 1) c4 pb ps sl ss iv hslpos hpbx hpsx hslx hssx hix
  set posw : Nat := posOf pb ps sl ss iv with hposw
  have hwP : Band.wires geDefs (F + 2) c4 uppBandP = [posw] :=
    wires_one_q geDefs (F + 2) c4 uppPosE posw hposv
  have hwL : Band.wires geDefs (F + 2) c4 uppBandL = strideWires pl 1 (2 ^ kL) := by
    rw [uppBandL, wires_range_q geDefs (F + 2) c4 _ _ pl (pl + 2 ^ kL)
      (valN_var _ _ _ _ _ hplx)
      (valN_add _ _ _ _ _ pl (2 ^ kL) (valN_var _ _ _ _ _ hplx)
        (valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hkLx)))]
    congr 1
    omega
  have hwH : Band.wires geDefs (F + 2) c4 uppBandH = strideWires ph 1 (2 ^ kH) := by
    rw [uppBandH, wires_range_q geDefs (F + 2) c4 _ _ ph (ph + 2 ^ kH)
      (valN_var _ _ _ _ _ hphx)
      (valN_add _ _ _ _ _ ph (2 ^ kH) (valN_var _ _ _ _ _ hphx)
        (valN_pow _ _ _ _ _ 2 kH (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hkHx)))]
    congr 1
    omega
  have hxu : toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "u")) = uv :=
    valN_toN (valN_var _ _ _ _ _ hux)
  have hxv : toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "v")) = vv :=
    valN_toN (valN_var _ _ _ _ _ hvx)
  have hxb : toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "b")) = bv :=
    valN_toN (valN_var _ _ _ _ _ hbx)
  -- ★ the parsed `ensures` cells, decoded: the position wire, and the two `pp` bands
  have hcells : ∀ p ∈ writerCells geDefs (F + 2) c4 uppPost,
      p = (posw, false) ∨ (∃ i, i < 2 ^ kL ∧ p = (pl + 1 * i, Nat.testBit uv i))
        ∨ (∃ i, i < 2 ^ kH ∧ p = (ph + 1 * i, Nat.testBit vv i)) := by
    intro p hp
    simp only [uppPost] at hp
    rcases (cells_tensor geDefs (F + 2) c4 _ _ p).mp hp with hp1 | hpH
    · rcases (cells_tensor geDefs (F + 2) c4 _ _ p).mp hp1 with hpP | hpL
      · exact Or.inl ((cells_ketConst_one geDefs (F + 2) c4 false uppBandP posw hwP p).mp hpP)
      · exact Or.inr (Or.inl ((cells_ketE_stride geDefs (F + 2) c4 (.var "u") uppBandL
          pl 1 (2 ^ kL) uv hwL hxu p).mp hpL))
    · exact Or.inr (Or.inr ((cells_ketE_stride geDefs (F + 2) c4 (.var "v") uppBandH
        ph 1 (2 ^ kH) vv hwH hxv p).mp hpH))
  have hposcb2 : posw < cb := hposcb iv hiv2
  -- (a) every `ensures` wire is in range
  have hA : ∀ p ∈ writerCells geDefs (F + 2) c4 uppPost, p.1 < dim := by
    intro p hp
    rcases hcells p hp with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> simp <;> omega
  -- (b) and OFF the record band `[cb, cb + Wv)`
  have hB : ∀ p ∈ writerCells geDefs (F + 2) c4 uppPost, ∀ i, i < Wv → p.1 ≠ cb + i := by
    intro p hp i _
    rcases hcells p hp with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> simp <;> omega
  -- (c) the parsed `assumes` starts the record band clean
  have hbasis : basisOf geDefs (F + 2) c4 uppPre (fun _ => false)
      = uppEnc posw pl ph kL kH bv uv vv := by
    show writeBits (Band.wires geDefs (F + 2) c4 uppBandH)
        (toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "v")))
        (writeBits (Band.wires geDefs (F + 2) c4 uppBandL)
          (toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "u")))
          (writeBits (Band.wires geDefs (F + 2) c4 uppBandP)
            (toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "b"))) (fun _ => false))) = _
    rw [hwP, hwL, hwH, hxb, hxu, hxv, uppEnc]
  have hC : ∀ i, i < Wv → basisOf geDefs (F + 2) c4 uppPre (fun _ => false) (cb + i) = false := by
    intro m _
    rw [hbasis]
    exact uppEnc_off posw pl ph kL kH bv uv vv (cb + m)
      (fun S hS => by omega) (fun S hS => by omega) (by omega)
  exact h hA hB hC

/-! ## §6 THE GATE — every theorem in this probe -/

#verify_clean ProbeMeasFrameDemo.demo_Frames_phAct
#verify_clean ProbeMeasFrameDemo.demo_mxStep_phLoop
#verify_clean ProbeMeasFrameDemo.demo_seq_two_unlookups
#verify_clean ProbeMeasFrameDemo.demo_meets_mx_of_the_parsed_row
#verify_clean ProbeMeasFrameDemo.demo_meets_mx_discharged

end ProbeMeasFrameDemo
