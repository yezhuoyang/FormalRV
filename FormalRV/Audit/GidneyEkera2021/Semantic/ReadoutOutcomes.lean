/-
  FormalRV.Audit.GidneyEkera2021.Semantic.ReadoutOutcomes —
  ★★★★★★★ **`60_GE2021.prog`'s `readout` BORN COLUMN: `Pr[ c[cb, cb+N) = u ] = 1`.**

  `Readout.lean` proves the `ensures` column (`readout_correct`).  The block declares a SECOND
  obligation that `specTriple` does not read:

      outcomes  Pr[ c[cb, cb + regWidth(bits, gSep, pieceLen)) = u ]  =  1

  and `specSat`'s sixth conjunct (`specOutcomesOf`) is what consumes it.  Across the three papers
  only NINE blocks carry a non-`none` `outcomes` line — every other block discharges the column
  vacuously (`outcomesHolds .none = True`).  This closes one of the nine.

  ── WHY THIS IS NOT `MzOutcomes` ──────────────────────────────────────────────
  `70_Gidney2025.prog`'s `mzDescending` is a DESTRUCTIVE sweep — its cell is
  `writeCell j r ⨾ writeCell r j`, which also returns the qubit to `|0⟩`, and its channel is
  `writeCell_pair_pureOf`.  `readout` measures and leaves the register alone (`ensures = assumes`),
  so its cell is a SINGLE `writeCell` and the fold is an assignment, not a swap.  ⚠ The two chains
  are genuinely different commands; only the Born-column ENDGAME (§4) is shared, and that part is
  already generic (`bandProj_recWires_support`, `bandReadsProb_of_support`, `trace_pureOf`).

  ⚠ THE LANGUAGE CONTRACT IS LOAD-BEARING.  `Com` has no clear instruction, so `writeCell` FLIPS
  the slot; it is an assignment only under `f r = false` — "records start at 0, a slot is written at
  most once".  `readout`'s input has that for free: `Assertion.toVec` pads every wire the `assumes`
  does not name with `|0⟩`, and the block's own `requires` separates the record band from the data
  band (`∀ i j < N . pBase + (numMults%2)*(wBase-pBase) + i ≠ cb + j`).
-/
import FormalRV.QParamSpec.Basis.Readout
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout
import FormalRV.QParamSpec.QParamBridge
import FormalRV.Audit.DeterministicOutcomes
import FormalRV.Examples.MeasAdder.Proof
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMeasuredRailBridge
open FormalRV.QParamSpec.BasisAncillaFreshness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisReadout
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell writeCell_pureOf)
open FormalRV.Examples.MeasAdder (specTriple_of_basis_mixture)
open FormalRV.QParamSpec.BasisRail (toBaseCom_unrollAsc valN_add valN_toN writer_proj_support
  writeBits_stride_at writeBits_stride_off strideWires)
open Matrix

/-- ★★★★★★ **`readout`'s PARSED BODY LOWERS TO `roChain`.**  Anchored on `ro_is_the_parse`, so the
command the Born column is proved about is the one `60_GE2021.prog` declares. -/
theorem ro_lower (dim B cb N gf : Nat) (env : VarEnv)
    (hNg : roNEg.eval env [] = N)
    (hBg : ∀ x : Nat, (roBEg.add (GExpr.var "i")).eval (("i", x) :: env) [] = B + x)
    (hcbg : ∀ x : Nat, ((GExpr.var "cb").add (GExpr.var "i")).eval (("i", x) :: env) []
      = cb + x) (venv : VarEnv := env) (aenv : ArrEnv := []) :
    (elabAt geGadgets aenv (gf + 2) env roLoop).toBaseCom aenv dim venv 0
      = some (roChain dim B cb N) := by
  rw [roLoop, FormalRV.QParam.elab_forRange]
  have hcnt : roNEg.eval env aenv - (GExpr.lit 0).eval env aenv = N := by
    change roNEg.eval env [] - 0 = _
    rw [hNg, Nat.sub_zero]
  have hlo : (GExpr.lit 0).eval env aenv = 0 := rfl
  rw [hcnt, hlo, roChain_eq_foldl]
  refine toBaseCom_unrollAsc aenv dim venv 0 _
    (fun k => writeCell dim (B + k) (cb + k)) (fun k => ?_) N
  have hBg' : (roBEg.add (GExpr.var "i")).eval (("i", 0 + k) :: env) aenv = B + (0 + k) :=
    hBg (0 + k)
  have hcbg' : ((GExpr.var "cb").add (GExpr.var "i")).eval (("i", 0 + k) :: env) aenv = cb + (0 + k) :=
    hcbg (0 + k)
  rw [FormalRV.QParam.elab_measure, hBg', hcbg']
  show (Circ.measure (GExpr.lit (B + (0 + k))) (GExpr.lit (cb + (0 + k)))).toBaseCom aenv dim venv 0
      = _
  rw [Nat.zero_add]
  show (some (Com.meas (0 + (B + k)) (Com.embedU (BaseUCom.X (cb + k))) Com.cskip)
      : Option (BaseCom dim)) = _
  rw [Nat.zero_add]
  rfl

/-! ## §5  ★★★★★★★★ THE BORN COLUMN.

The record band's projector stabilises the final state one-sidedly (§2's value lemma, wire by
wire), so the read collapses to the trace, which is `1`. -/

theorem ro_outcomes_pin :
    geReadoutReq.outcomes
      = Outcomes.prCmp roCBand (SExpr.var "u") CmpOp.eq (SExpr.lit 1) := rfl

/-- the parsed RECORD band, as wires. -/
theorem ro_c_wires (de : DefEnv) (F : Nat) (c : Ctx) (N cb : Nat)
    (hN : SExpr.evalF de F c roNE = ((N : Nat) : ℂ))
    (hcb : SExpr.evalF de F c (SExpr.var "cb") = ((cb : Nat) : ℂ))
    (hRec : c.recBase = 0) :
    roCBand.wires de F c = FormalRV.QParamSpec.QParamSpec.Bridge.recWires cb N := by
  have hhi : SExpr.evalF de F c ((SExpr.var "cb").add roNE) = ((cb + N : Nat) : ℂ) :=
    valN_add de F c _ _ cb N hcb hN
  show (Band.range Space.c (SExpr.var "cb") ((SExpr.var "cb").add roNE)).wires de F c = _
  simp only [Band.wires, FormalRV.QParamSpec.QParamSpec.Bridge.recWires, hRec,
    beq_self_eq_true, if_pos, valN_toN hcb, valN_toN hhi, Nat.add_sub_cancel_left,
    Nat.zero_add]

/-- the input state the `assumes` denotes. -/
noncomputable def roEnc (B N u : Nat) : BasisFn :=
  writeBits (strideWires B 1 N) u (fun _ => false)

/-- a record slot is clean on the input — it lies off the data band.  ⚠ THIS is where the block's
`requires` separation conjunct is spent. -/
theorem roEnc_offBand (B N u cb i : Nat) (hi : i < N)
    (hsep : ∀ a b : Nat, a < N → b < N → B + a ≠ cb + b) :
    roEnc B N u (cb + i) = false := by
  unfold roEnc
  rw [writeBits_stride_off B 1 u N _ (cb + i)
    (fun k hk he => hsep k i hk hi (by omega))]

#verify_clean FormalRV.Framework.update_self
#verify_clean FormalRV.QParamSpec.BasisReadout.writeCell_assign
#verify_clean FormalRV.QParamSpec.BasisReadout.roFold_slot_above
#verify_clean FormalRV.QParamSpec.BasisReadout.roFold_wire
#verify_clean FormalRV.QParamSpec.BasisReadout.roFold_slot
#verify_clean FormalRV.QParamSpec.BasisReadout.roChan
#verify_clean FormalRV.QParamSpec.BasisReadout.roChain_eq_foldl
#verify_clean FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.ro_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.ro_outcomes_pin
#verify_clean FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.ro_c_wires


/-! ### §5b  A `creg`-TOLERANT ROW PRODUCER.

⚠ `FormalRV.Examples.MeasAdder.specTriple_of_basis_mixture` asks for `b.ensures = some { ket := … }` — an
assertion literal whose `creg` is the DEFAULT `[]`.  Since 2026-08-31 an `ensures` may carry a
classical column, and `specTriple` does not read it (`Assertion.asWriter`/`toVec` look only at the
ket), so the hypothesis is stricter than the conclusion needs.  This is the same proof with the two
assertions taken apart from their kets. -/
theorem specTriple_of_basis_mixture_creg
    (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (A E : Assertion) (pre post : Writer)
    (hA : b.assumes = some A) (hAk : A.ket = .w pre)
    (hE : b.ensures = some E) (hEk : E.ket = .w post)
    (hpre : isBasisWriter pre = true)
    (hrun : FormalRV.QParamSpec.QParamSpec.underBinders de F b.binders c (fun c' =>
        ∃ sigma : DensityMat dim,
          sigmaᴴ = sigma
          ∧ Writer.proj de F c' dim post * sigma = sigma
          ∧ c_eval C (pureOf dim (basisOf de F c' pre (fun _ => false))) = sigma)) :
    specTriple b de F c dim C := by
  unfold specTriple
  refine FormalRV.QParamSpec.QParamSpec.Meaning.underBinders_mp1 de F b.binders c _ _ ?_ hrun
  intro c' hc'
  obtain ⟨sigma, hs, hp, hch⟩ := hc'
  rw [hA, hE]
  simp only [Assertion.asWriter, Assertion.toVec, hAk, hEk]
  rw [FormalRV.QParamSpec.QParamSpec.Meaning.toVec_of_isBasis _ _ _ _ _ hpre]
  show satisfiesWriter de F c' dim post (c_eval C (pureOf dim _))
  rw [hch]
  exact FormalRV.QParamSpec.QParamSpec.Meaning.satisfiesWriter_of_support _ _ _ _ _ _ hs hp

/-! ## §6  ★★★★★★★★★ ONE SET OF BAND FACTS — BOTH COLUMNS.

The `ensures` now names the record band, so the post-condition and the Born read are about the SAME
object.  §6a computes the final basis function on both bands; §6b turns that into the `ensures`
(`specTriple`), and §6c turns the SAME record-band factor into the `outcomes` via
`DeterministicOutcomes.outcomes_of_ensures_record_factor` — which knows nothing about this circuit.
-/

theorem strideWires_one_eq_recWires (B N : Nat) :
    strideWires B 1 N = FormalRV.QParamSpec.QParamSpec.Bridge.recWires B N := by
  show (List.range N).map (fun j => B + 1 * j) = (List.range N).map (fun j => B + j)
  simp

theorem pureOf_conjT (dim : Nat) (g : BasisFn) : (pureOf dim g)ᴴ = pureOf dim g := by
  show (f_to_vec dim g * (f_to_vec dim g)ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rfl

/-! ### §6a  THE FINAL BASIS FUNCTION, ON BOTH BANDS. -/

theorem ro_band_q (B cb N u : Nat) (hsep : ∀ a b : Nat, a < N → b < N → B + a ≠ cb + b)
    (i : Nat) (hi : i < N) :
    roFold B cb N (roEnc B N u) (B + i) = Nat.testBit u i := by
  rw [roFold_wire B cb N hsep N (le_refl N) _ i hi]
  have h := writeBits_stride_at B 1 u (by omega) N (fun _ => false) i hi
  rwa [Nat.one_mul] at h

theorem ro_band_c (B cb N u : Nat) (hsep : ∀ a b : Nat, a < N → b < N → B + a ≠ cb + b)
    (i : Nat) (hi : i < N) :
    roFold B cb N (roEnc B N u) (cb + i) = Nat.testBit u i := by
  rw [roFold_slot B cb N hsep N (le_refl N) _ i hi]
  have h := writeBits_stride_at B 1 u (by omega) N (fun _ => false) i hi
  rwa [Nat.one_mul] at h

/-! ### §6b  THE ROW — the `ensures`, record band included. -/

/-- ★★★★★★★★ **`60_GE2021`'s `readout` MEETS ITS REPAIRED SPEC** — the quantum band still holds
`u`, AND the record band now holds `u` too, which is what the `ensures` says since 2026-08-31.

⚠ The old `readout_correct` could not be extended to this: its `BitAt` route carried
`hq : q ≠ cb + x`, i.e. it EXCLUDED the record slots by construction.  This one goes through the
loop's channel, where a record slot is an ordinary wire. -/
theorem readout_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim N B cb : Nat)
    (hwd : ∀ k : Nat, k < N → B + k < dim)
    (hcd : cb + N ≤ dim)
    (hsep : ∀ a b : Nat, a < N → b < N → B + a ≠ cb + b)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "u" z) roLO = ((B : Nat) : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "u" z) (roLO.add roNE) = ((B + N : Nat) : ℂ))
    (hNE : ∀ z : ℂ, SExpr.evalF de F (c.withVar "u" z) roNE = ((N : Nat) : ℂ))
    (hcb : ∀ z : ℂ, SExpr.evalF de F (c.withVar "u" z) (SExpr.var "cb") = ((cb : Nat) : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "u" (j : ℂ)) (SExpr.var "u")) = j)
    (hRec : ∀ z : ℂ, (c.withVar "u" z).recBase = 0) :
    specTriple geReadoutReq de F c dim (roChain dim B cb N) := by
  refine specTriple_of_basis_mixture_creg geReadoutReq de F c dim _ _ _ _ _
    ro_assumes rfl ro_ensures rfl rfl ?_
  rw [ro_binders]
  intro j _hj
  set cu : Ctx := c.withVar "u" ((j : Nat) : ℂ) with hcu
  -- the two bands' wire lists
  have hwQ : Band.wires de F cu roBand
      = FormalRV.QParamSpec.QParamSpec.Bridge.recWires B N := by
    rw [roBand, FormalRV.QParamSpec.BasisRail.wires_range_q de F cu _ _ B (B + N)
      (hB _) (hH _)]
    rw [show B + N - B = N from by omega, strideWires_one_eq_recWires]
  have hwC : Band.wires de F cu roCBand
      = FormalRV.QParamSpec.QParamSpec.Bridge.recWires cb N :=
    ro_c_wires de F cu N cb (hNE _) (hcb _) (hRec _)
  have hxc : toN (SExpr.evalF de F cu (SExpr.var "u")) = j := hX j
  -- the input state the `assumes` denotes
  have hbasis : basisOf de F cu (Writer.ketE (SExpr.var "u") roBand) (fun _ => false)
      = roEnc B N j := by
    show writeBits (Band.wires de F cu roBand) (toN (SExpr.evalF de F cu (SExpr.var "u")))
      (fun _ => false) = _
    rw [hwQ, hxc, ← strideWires_one_eq_recWires]
    rfl
  -- the two band supports, from §6a
  have hsQ : Writer.proj de F cu dim (Writer.ketE (SExpr.var "u") roBand)
      * pureOf dim (roFold B cb N (roEnc B N j)) = pureOf dim (roFold B cb N (roEnc B N j)) := by
    show bandProj dim (Band.wires de F cu roBand)
      (fun k => Nat.testBit (toN (SExpr.evalF de F cu (SExpr.var "u"))) k) * _ = _
    rw [hwQ, hxc]
    exact FormalRV.QParamSpec.QParamSpec.Bridge.bandProj_recWires_support _ B N _
      (fun i hi => FormalRV.Audit.DeterministicOutcomes.proj_pureOf dim (B + i)
        (hwd i hi) _ _ (ro_band_q B cb N j hsep i hi))
  have hsC : Writer.proj de F cu dim (Writer.ketE (SExpr.var "u") roCBand)
      * pureOf dim (roFold B cb N (roEnc B N j)) = pureOf dim (roFold B cb N (roEnc B N j)) := by
    show bandProj dim (Band.wires de F cu roCBand)
      (fun k => Nat.testBit (toN (SExpr.evalF de F cu (SExpr.var "u"))) k) * _ = _
    rw [hwC, hxc]
    exact FormalRV.QParamSpec.QParamSpec.Bridge.bandProj_recWires_support _ cb N _
      (fun i hi => FormalRV.Audit.DeterministicOutcomes.proj_pureOf dim (cb + i)
        (by omega) _ _ (ro_band_c B cb N j hsep i hi))
  refine ⟨pureOf dim (roFold B cb N (roEnc B N j)), pureOf_conjT dim _, hsQ, ?_⟩
  rw [hbasis]
  exact roChan dim B cb N hwd hcd N (le_refl N) _
    (fun i hi => roEnc_offBand B N j cb i hi hsep)


/-! ### §6d  ★★★★★★★★★ THE CLASSICAL COLUMN — WHAT THE `ensures` SAYS ABOUT THE RECORD.

`specCregOf` is the meaning of the `ensures`' equational half (`c[cb, cb+N) = u`).  It is a SUPPORT
statement, which is exactly what a Born read consumes — so §6e is a two-line corollary and needs no
circuit reasoning at all. -/

theorem readout_creg (de : DefEnv) (F : Nat) (c : Ctx) (dim N B cb : Nat)
    (hwd : ∀ k : Nat, k < N → B + k < dim)
    (hcd : cb + N ≤ dim)
    (hsep : ∀ a b : Nat, a < N → b < N → B + a ≠ cb + b)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "u" z) roLO = ((B : Nat) : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "u" z) (roLO.add roNE) = ((B + N : Nat) : ℂ))
    (hNE : ∀ z : ℂ, SExpr.evalF de F (c.withVar "u" z) roNE = ((N : Nat) : ℂ))
    (hcb : ∀ z : ℂ, SExpr.evalF de F (c.withVar "u" z) (SExpr.var "cb") = ((cb : Nat) : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "u" (j : ℂ)) (SExpr.var "u")) = j)
    (hRec : ∀ z : ℂ, (c.withVar "u" z).recBase = 0) :
    specCregOf geReadoutReq de F c dim (roChain dim B cb N) := by
  show FormalRV.QParamSpec.QParamSpec.underBinders de F geReadoutReq.binders c _
  rw [ro_binders]
  intro j _hj
  set cu : Ctx := c.withVar "u" ((j : Nat) : ℂ) with hcu
  have hwQ : Band.wires de F cu roBand
      = FormalRV.QParamSpec.QParamSpec.Bridge.recWires B N := by
    rw [roBand, FormalRV.QParamSpec.BasisRail.wires_range_q de F cu _ _ B (B + N) (hB _) (hH _)]
    rw [show B + N - B = N from by omega, strideWires_one_eq_recWires]
  have hxc : toN (SExpr.evalF de F cu (SExpr.var "u")) = j := hX j
  have hbasis : basisOf de F cu (Writer.ketE (SExpr.var "u") roBand) (fun _ => false)
      = roEnc B N j := by
    show writeBits (Band.wires de F cu roBand) (toN (SExpr.evalF de F cu (SExpr.var "u")))
      (fun _ => false) = _
    rw [hwQ, hxc, ← strideWires_one_eq_recWires]
    rfl
  have hchan : c_eval (roChain dim B cb N) (pureOf dim (roEnc B N j))
      = pureOf dim (roFold B cb N (roEnc B N j)) :=
    roChan dim B cb N hwd hcd N (le_refl N) _
      (fun i hi => roEnc_offBand B N j cb i hi hsep)
  -- the column is a ONE-clause list, and its clause is the record band's support
  simp only [ro_assumes, ro_ensures]
  intro pr hpr
  have hp : pr = (roCBand, SExpr.var "u") := by simpa using hpr
  subst hp
  have htv : Assertion.toVec de F cu dim { ket := Ket.w (Writer.ketE (SExpr.var "u") roBand) }
        * (Assertion.toVec de F cu dim
            { ket := Ket.w (Writer.ketE (SExpr.var "u") roBand) })ᴴ
      = pureOf dim (roEnc B N j) := by
    simp only [Assertion.toVec]
    rw [FormalRV.QParamSpec.QParamSpec.Meaning.toVec_of_isBasis _ _ _ _ _ rfl, hbasis]
    rfl
  show bandProj dim (Band.wires de F cu roCBand)
      (fun k => Nat.testBit (toN (SExpr.evalF de F cu (SExpr.var "u"))) k)
      * c_eval (roChain dim B cb N) _ = _
  rw [htv, hchan, ro_c_wires de F cu N cb (hNE _) (hcb _) (hRec _), hxc]
  exact FormalRV.QParamSpec.QParamSpec.Bridge.bandProj_recWires_support _ cb N _
    (fun i hi => FormalRV.Audit.DeterministicOutcomes.proj_pureOf dim (cb + i)
      (by omega) _ _ (ro_band_c B cb N j hsep i hi))

#verify_clean FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.specTriple_of_basis_mixture_creg
#verify_clean FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.readout_creg

/-! ### §6c  THE BORN COLUMN — the SAME record factor, read as a probability. -/

/-- ★★★★★★★★★ **`readout`'s `outcomes` IS ITS `ensures`' RECORD FACTOR.**  No circuit reasoning
appears: `hsC` above is the post-condition's classical half, and
`outcomes_of_ensures_record_factor` reads it as a Born probability. -/
theorem readout_outcomes (de : DefEnv) (F : Nat) (c : Ctx) (dim N B cb u : Nat)
    (hwd : ∀ k : Nat, k < N → B + k < dim)
    (hcd : cb + N ≤ dim)
    (hsep : ∀ a b : Nat, a < N → b < N → B + a ≠ cb + b)
    (hNE : SExpr.evalF de F (c.withVar "u" ((u : Nat) : ℂ)) roNE = ((N : Nat) : ℂ))
    (hcb : SExpr.evalF de F (c.withVar "u" ((u : Nat) : ℂ)) (SExpr.var "cb") = ((cb : Nat) : ℂ))
    (hu : toN (SExpr.evalF de F (c.withVar "u" ((u : Nat) : ℂ)) (SExpr.var "u")) = u)
    (hRec : (c.withVar "u" ((u : Nat) : ℂ)).recBase = 0) :
    specOutcomes geReadoutReq de F (c.withVar "u" ((u : Nat) : ℂ)) dim
      (c_eval (roChain dim B cb N) (pureOf dim (roEnc B N u))) := by
  set cu : Ctx := c.withVar "u" ((u : Nat) : ℂ) with hcu
  have hchan : c_eval (roChain dim B cb N) (pureOf dim (roEnc B N u))
      = pureOf dim (roFold B cb N (roEnc B N u)) :=
    roChan dim B cb N hwd hcd N (le_refl N) _
      (fun i hi => roEnc_offBand B N u cb i hi hsep)
  refine FormalRV.Audit.DeterministicOutcomes.outcomes_of_ensures_record_factor
    geReadoutReq de F cu dim roCBand (SExpr.var "u") _ ro_outcomes_pin ?_ ?_
  · show Writer.proj de F cu dim (Writer.ketE (SExpr.var "u") roCBand) * _ = _
    rw [hchan]
    show bandProj dim (Band.wires de F cu roCBand)
      (fun k => Nat.testBit (toN (SExpr.evalF de F cu (SExpr.var "u"))) k) * _ = _
    rw [ro_c_wires de F cu N cb hNE hcb hRec, hu]
    exact FormalRV.QParamSpec.QParamSpec.Bridge.bandProj_recWires_support _ cb N _
      (fun i hi => FormalRV.Audit.DeterministicOutcomes.proj_pureOf dim (cb + i)
        (by omega) _ _ (ro_band_c B cb N u hsep i hi))
  · rw [hchan]
    exact FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf dim _

#verify_clean FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.strideWires_one_eq_recWires
#verify_clean FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.pureOf_conjT
#verify_clean FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.ro_band_q
#verify_clean FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.ro_band_c
#verify_clean FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.readout_correct
#verify_clean FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.readout_outcomes

end FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes
