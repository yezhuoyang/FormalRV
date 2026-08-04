/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.SweepDeferral
  ═══════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE SWEEP-LEVEL MEASUREMENT DEFERRAL FOR THE SHIPPED
  `ge2021Unlookup` — the residual `Deferral` named, discharged.**

  ## What this closes

  `Deferral.lean` proved the deferral PER OUTPUT BIT and named exactly one residual: lifting it across
  the whole `W`-bit sweep, which needs (i) the per-bit blocks of different bits to commute and (ii)
  the bits to sit on DIFFERENT WIRES.  Both are now available —

  * `Deferral.measBlock_cifU_comm` / `Deferral.cifU_comm` — the cross-bit commutations,
  * `PosDistinct.unlkPos_inj` — the layout injectivity,
  * `FoldAlgebra.three_sweeps_fuse` — the generic `foldl` assembly,

  — and §3 puts them together at the shipped gadget's own lowered stages.

  ## The obligation / proof boundary, stated plainly

  Three hypotheses remain, and all three are about the CORRECTION family `U` alone:

      hUproj  each correction commutes with the projector at EVERY output wire
      hUH     each correction commutes with the Hadamard at every OTHER bit's wire
      hUX     each correction commutes with the reset `X` at every other bit's wire

  Physically these say one thing: **the correction is supported off the output register.**  For
  `ge2021Unlookup` the correction is `maskedPhaseFlips`, which acts on the power-product registers, so
  they are the right obligations to have factored out rather than assumed away.

  ⚠ They are NOT discharged here, and this module does not claim they are.  Discharging them requires
  expanding the gadget's `Circ.call` factors (`toBaseCom`'s `.call` arm is `none`, so the correction
  stage does not lower at all until `Circ.instantiate` runs) and then reading off `maskedPhaseFlips`'s
  support.  That is the next increment, and it is a statement about ONE gadget rather than about the
  deferral rule.

  ⚠ Everything else — the per-bit fusion, all three cross-bit commutation families for the measure and
  reset sweeps, the `Nodup`, the `foldl` assembly — is proved.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Deferral
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.FoldAlgebra
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupSweepDeferral

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.MeasuredLookupUncompute (measBitUncompute)
open FormalRV.Shor.Program.GateLang
open Matrix
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease
  (unlkPos unlkMeasureAll unlkResetAll unlkMeasureAll_toBaseCom unlkResetAll_toBaseCom)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral
  (cifU measBlock shipWire deferred_single_wire cifU_comm measBlock_cifU_comm
   uc_eval_app1_proj_comm proj_comm)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
  (blockProd three_sweeps_fuse blockProd_snoc)
open FormalRV.Shor.MeasuredLookupUncompute
  (measWordUncompute measWordUncompute_perfect clearWord)

set_option autoImplicit false

noncomputable section

/-! ## §1. SINGLE-QUBIT GATES ON DISTINCT WIRES COMMUTE

The reset sweep's `X` and the measurement sweep's `H` are both `UCom.app1`.  On distinct wires they
commute for the same reason a gate commutes with a distant projector — disjoint `pad_u` support. -/

/-- **★★★ TWO SINGLE-QUBIT GATES ON DISTINCT WIRES COMMUTE.**

Generic in both gates, so it covers `X`/`H`, `H`/`Rz`, and anything else `UCom.app1` carries. -/
theorem uc_eval_app1_app1_comm (dim p q : Nat) (U V : BaseUnitary 1) (hpq : p ≠ q) :
    uc_eval (UCom.app1 U p : BaseUCom dim) * uc_eval (UCom.app1 V q : BaseUCom dim)
      = uc_eval (UCom.app1 V q : BaseUCom dim) * uc_eval (UCom.app1 U p : BaseUCom dim) := by
  cases U with
  | R a b c =>
      cases V with
      | R a' b' c' =>
          show pad_u dim p (rotation a b c) * pad_u dim q (rotation a' b' c') = _
          exact pad_u_disjoint_comm' dim p q _ _ hpq

/-! ## §2. ★★★★★ THE SWEEP THEOREM

`M`, `C`, `R` are the three stages the shipped gadget emits per bit; `F` is the fused
`measBitUncompute` the coherence theory is stated about. -/

/-- **★★★★★ THE THREE DEFERRED SWEEPS OF THE SHIPPED UNLOOKUP FUSE INTO THE MEASURED UNCOMPUTE.**

    (∏ₖ H pₖ ⨾ meas pₖ) ⨾ (∏ₖ cif pₖ (U k)) ⨾ (∏ₖ cif pₖ (X pₖ))
      ⩮  ∏ₖ measBitUncompute dim pₖ (U k)

over any index list with distinct wires.  The reset sweep's own commutations are DERIVED here (from
`hinj` alone, via §1 and `uc_eval_app1_proj_comm`); only the correction family's three obligations are
hypotheses, and they say exactly "the correction is supported off the output register".

⇒ This is the sweep-level identification `Deferral` §6 explicitly did not assert. -/
theorem sweep_defers (dim : Nat) (pos : Nat → Nat) (U : Nat → BaseUCom dim) (l : List Nat)
    (hnd : l.Nodup)
    (hlt : ∀ k ∈ l, pos k < dim)
    (hinj : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → pos k ≠ pos k')
    (hUproj : ∀ k ∈ l, ∀ k' ∈ l, ∀ b : Bool,
      uc_eval (U k) * proj (pos k') dim b = proj (pos k') dim b * uc_eval (U k))
    (hUH : ∀ k ∈ l, ∀ k' ∈ l, uc_eval (U k) * uc_eval (BaseUCom.H (pos k') : BaseUCom dim)
      = uc_eval (BaseUCom.H (pos k') : BaseUCom dim) * uc_eval (U k))
    (hUX : ∀ k ∈ l, ∀ k' ∈ l, uc_eval (BaseUCom.X (pos k') : BaseUCom dim) * uc_eval (U k)
      = uc_eval (U k) * uc_eval (BaseUCom.X (pos k') : BaseUCom dim)) :
    c_equiv
      (Com.useq
        (Com.useq
          (blockProd (fun k => measBlock (pos k)) l)
          (blockProd (fun k => cifU (pos k) (U k)) l))
        (blockProd (fun k => cifU (pos k) (BaseUCom.X (pos k))) l))
      (blockProd (fun k => measBitUncompute dim (pos k) (U k)) l) := by
  -- `X` at one wire commutes with the projector at any OTHER wire.
  have hXproj : ∀ (a b : Nat), a ≠ b → ∀ c : Bool,
      uc_eval (BaseUCom.X a : BaseUCom dim) * proj b dim c
        = proj b dim c * uc_eval (BaseUCom.X a : BaseUCom dim) := by
    intro a b hab c
    exact uc_eval_app1_proj_comm dim a b _ c hab
  -- …and with the Hadamard at any other wire.
  have hXH : ∀ (a b : Nat), a ≠ b →
      uc_eval (BaseUCom.X a : BaseUCom dim) * uc_eval (BaseUCom.H b : BaseUCom dim)
        = uc_eval (BaseUCom.H b : BaseUCom dim) * uc_eval (BaseUCom.X a : BaseUCom dim) := by
    intro a b hab
    exact uc_eval_app1_app1_comm dim a b _ _ hab
  refine three_sweeps_fuse _ _ _ _ l hnd ?_ ?_ ?_ ?_
  · -- per-bit fusion
    intro k hk
    exact deferred_single_wire dim (pos k) (U k)
      (hUproj k hk k hk true) (hUproj k hk k hk false)
  · -- correction of bit k past the measurement block of bit k'
    intro k hk k' hk' hne
    exact c_equiv_sym (measBlock_cifU_comm dim (pos k') (pos k) (U k)
      (fun e => hinj k' hk' k hk (Ne.symm hne) e)
      (hUproj k hk k' hk' true) (hUproj k hk k' hk' false) (hUH k hk k' hk'))
  · -- reset of bit k past the measurement block of bit k' — fully DERIVED from `hinj`
    intro k hk k' hk' hne
    have hne' : pos k' ≠ pos k := hinj k' hk' k hk (Ne.symm hne)
    exact c_equiv_sym (measBlock_cifU_comm dim (pos k') (pos k) (BaseUCom.X (pos k))
      hne'
      (hXproj (pos k) (pos k') (Ne.symm hne') true)
      (hXproj (pos k) (pos k') (Ne.symm hne') false)
      (hXH (pos k) (pos k') (Ne.symm hne')))
  · -- reset of bit k past the correction of bit k'
    intro k hk k' hk' hne
    have hne' : pos k ≠ pos k' := hinj k hk k' hk' hne
    exact cifU_comm dim (pos k) (pos k') (BaseUCom.X (pos k)) (U k')
      (hXproj (pos k) (pos k') hne' true) (hXproj (pos k) (pos k') hne' false)
      (hUproj k' hk' k hk true) (hUproj k' hk' k hk false)
      (fun b b' => proj_comm dim (pos k') (pos k) (hlt k' hk') (hlt k hk) b b')
      (hUX k' hk' k hk)

/-! ## §3. ★★★★★ AT THE SHIPPED GADGET'S OWN LOWERED STAGES

§2 is about an abstract wire family.  §3 pins it to the two stages `MeasuredRelease` proves the
frozen `ge2021Unlookup` lowers to, and to the wire family `PosDistinct` proves injective. -/

/-- **⚠★★★ THE MEASUREMENT SWEEP THE FROZEN GADGET LOWERS TO IS EXACTLY A `blockProd` OF
`measBlock`.**  `rfl` after `unlkMeasureAll_toBaseCom` — so §2 applies to the program's own term, not
to a re-transcription of it. -/
theorem shipped_measure_sweep_is_blockProd (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) :
    (unlkMeasureAll WE posBaseE posStrideE segLenE segStrideE).toBaseCom aenv dim env off
      = some (blockProd
          (fun k => measBlock (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE))
          (List.range (WE.eval env aenv - (GExpr.lit 0).eval env aenv))) :=
  unlkMeasureAll_toBaseCom dim aenv env off WE posBaseE posStrideE segLenE segStrideE

/-- **⚠★★★ AND SO IS THE RESET SWEEP.** -/
theorem shipped_reset_sweep_is_blockProd (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) :
    (unlkResetAll WE posBaseE posStrideE segLenE segStrideE).toBaseCom aenv dim env off
      = some (blockProd
          (fun k => cifU (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE)
            (BaseUCom.X (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE)))
          (List.range (WE.eval env aenv - (GExpr.lit 0).eval env aenv))) :=
  unlkResetAll_toBaseCom dim aenv env off WE posBaseE posStrideE segLenE segStrideE

/-- **★★★★★ THE SHIPPED UNLOOKUP'S DEFERRED SWEEPS FUSE — at its own wires, with its own layout.**

The wire family is `shipWire`, the indices are `List.range W`, and the distinctness hypothesis is
supplied by `PosDistinct.unlkPos_inj` from the layout parameters — no distinctness is assumed.

⇒ Combined with §3's two `rfl` anchors this is a theorem about the term `Circ.toBaseCom` produces for
the frozen `ge2021Unlookup`'s first and last stages, not about a lookalike. -/
theorem shipped_sweep_defers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off W : Nat)
    (posBaseE posStrideE segLenE segStrideE : GExpr) (U : Nat → BaseUCom dim)
    (pb ps sl ss : Nat)
    (hpb : ∀ k, posBaseE.eval (("i", k) :: env) aenv = pb)
    (hps : ∀ k, posStrideE.eval (("i", k) :: env) aenv = ps)
    (hsl : ∀ k, segLenE.eval (("i", k) :: env) aenv = sl)
    (hss : ∀ k, segStrideE.eval (("i", k) :: env) aenv = ss)
    (hlen : 0 < sl) (hpos : 0 < ps) (hstride : ps * sl ≤ ss)
    (hzero : (GExpr.lit 0).eval env aenv = 0)
    (hlt : ∀ k ∈ List.range W,
      shipWire aenv env off k posBaseE posStrideE segLenE segStrideE < dim)
    (hUproj : ∀ k ∈ List.range W, ∀ k' ∈ List.range W, ∀ b : Bool,
      uc_eval (U k) * proj (shipWire aenv env off k' posBaseE posStrideE segLenE segStrideE) dim b
        = proj (shipWire aenv env off k' posBaseE posStrideE segLenE segStrideE) dim b
          * uc_eval (U k))
    (hUH : ∀ k ∈ List.range W, ∀ k' ∈ List.range W,
      uc_eval (U k) * uc_eval (BaseUCom.H
          (shipWire aenv env off k' posBaseE posStrideE segLenE segStrideE) : BaseUCom dim)
        = uc_eval (BaseUCom.H
            (shipWire aenv env off k' posBaseE posStrideE segLenE segStrideE) : BaseUCom dim)
          * uc_eval (U k))
    (hUX : ∀ k ∈ List.range W, ∀ k' ∈ List.range W,
      uc_eval (BaseUCom.X
          (shipWire aenv env off k' posBaseE posStrideE segLenE segStrideE) : BaseUCom dim)
        * uc_eval (U k)
        = uc_eval (U k) * uc_eval (BaseUCom.X
            (shipWire aenv env off k' posBaseE posStrideE segLenE segStrideE) : BaseUCom dim)) :
    c_equiv
      (Com.useq
        (Com.useq
          (blockProd (fun k =>
            measBlock (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE))
            (List.range W))
          (blockProd (fun k =>
            cifU (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE) (U k))
            (List.range W)))
        (blockProd (fun k =>
          cifU (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE)
            (BaseUCom.X (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE)))
          (List.range W)))
      (blockProd (fun k =>
        measBitUncompute dim
          (shipWire aenv env off k posBaseE posStrideE segLenE segStrideE) (U k))
        (List.range W)) := by
  refine sweep_defers dim _ U (List.range W) (List.nodup_range) hlt ?_ hUproj hUH hUX
  intro k _ k' _ hne hcollide
  refine hne ?_
  -- The wires collide only if the indices do, by the layout's injectivity.
  have hraw : (unlkPos posBaseE posStrideE segLenE segStrideE).eval
        (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
      = (unlkPos posBaseE posStrideE segLenE segStrideE).eval
        (("i", (GExpr.lit 0).eval env aenv + k') :: env) aenv := by
    have := hcollide
    unfold shipWire at this
    omega
  rw [hzero] at hraw
  simpa using FormalRV.Shor.ProgramAdapters.GE2021UnlookupPosDistinct.unlkPos_inj
    aenv env posBaseE posStrideE segLenE segStrideE pb ps sl ss hpb hps hsl hss
    hlen hpos hstride (by simpa using hraw)

/-! ## §4. ⚠★★★ THE HYPOTHESIS CLASS IS INHABITED, BY A NON-TRIVIAL CORRECTION

§2 factors three obligations out onto the correction family.  A reader is entitled to ask whether any
correction satisfies all three at once — if none did, §2 would verify clean and say nothing.

§4 answers with a JOINT witness: a correction that is a genuine bit flip on a scratch wire off the
output register satisfies all three simultaneously.  ⚠ It is not the identity — `Deferral`'s
`frame_fails_for_X` proves `Gate.X` acts non-trivially on the wire it names — so this is not the
degenerate witness. -/

/-- ⚠★★★ **JOINT WITNESS.**  A correction supported on a single scratch wire `w`, disjoint from every
output wire, discharges all three of §2's obligations at once.

⇒ `sweep_defers` is not vacuous, and the three obligations are exactly "supported off the output
register" rather than something no gadget could meet. -/
theorem sweep_hypotheses_inhabited (dim : Nat) (pos : Nat → Nat) (w : Nat) (l : List Nat)
    (hw : ∀ k ∈ l, w ≠ pos k) :
    (∀ k ∈ l, ∀ k' ∈ l, ∀ b : Bool,
        uc_eval (BaseUCom.X w : BaseUCom dim) * proj (pos k') dim b
          = proj (pos k') dim b * uc_eval (BaseUCom.X w : BaseUCom dim))
    ∧ (∀ k ∈ l, ∀ k' ∈ l,
        uc_eval (BaseUCom.X w : BaseUCom dim)
            * uc_eval (BaseUCom.H (pos k') : BaseUCom dim)
          = uc_eval (BaseUCom.H (pos k') : BaseUCom dim)
            * uc_eval (BaseUCom.X w : BaseUCom dim))
    ∧ (∀ k ∈ l, ∀ k' ∈ l,
        uc_eval (BaseUCom.X (pos k') : BaseUCom dim) * uc_eval (BaseUCom.X w : BaseUCom dim)
          = uc_eval (BaseUCom.X w : BaseUCom dim)
            * uc_eval (BaseUCom.X (pos k') : BaseUCom dim)) :=
  ⟨fun _ _ k' hk' b => uc_eval_app1_proj_comm dim w (pos k') _ b (hw k' hk'),
   fun _ _ k' hk' => uc_eval_app1_app1_comm dim w (pos k') _ _ (hw k' hk'),
   fun _ _ k' hk' => uc_eval_app1_app1_comm dim (pos k') w _ _ (Ne.symm (hw k' hk'))⟩

/-- ⚠★★ **AND THE WITNESS REALLY IS A NON-TRIVIAL CORRECTION**, not a disguised identity: the gate it
uses fails the frame condition at its own wire, i.e. it writes something. -/
theorem sweep_witness_is_not_the_identity (w : Nat) :
    ¬ (∀ f : Nat → Bool,
      FormalRV.BQAlgo.Gate.applyNat (FormalRV.Framework.Gate.X w) f w = f w) :=
  FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral.frame_fails_for_X w

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupSweepDeferral.sweep_hypotheses_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupSweepDeferral.sweep_witness_is_not_the_identity
/-! ## §5. ★★★★★ FROM "WHAT THE CHANNEL IS" TO "WHAT THE CHANNEL DOES"

§2–§4 say the shipped deferred sweeps ARE `∏ₖ measBitUncompute`.  They do not say what that computes.

`MeasuredLookupUncompute.measWordUncompute_perfect` (`:242`) does: on an arbitrary finite
superposition it clears the whole word register to `|0…0⟩`, with every coefficient and every
cross-branch coherence intact.  ⚠ That theorem had **never been connected to a frozen gadget** — a
grep for `measWordUncompute` across `ProgramAdapters/` returns only comments.

The connection is one equation: `blockProd` of `measBitUncompute`s and `measWordUncompute` are the
SAME left-nested fold, by construction.  §5a is that; §5b is the payoff. -/

/-- **★★★★★ THE MISSING EQUATION — the two recursions coincide.**

`blockProd` folds left from `Com.cskip` (`FoldAlgebra.lean:55`); `measWordUncompute` recurses
`W+1 => useq (… W) (measBitUncompute … W)` (`MeasuredLookupUncompute.lean:85`).  Those are the same
term.  ⇒ Every `blockProd`-shaped sweep theorem in this column can now be handed to the
`measWordUncompute` theory. -/
theorem blockProd_measBit_eq_measWordUncompute (dim : Nat) (pos : Nat → Nat)
    (P : Nat → BaseUCom dim) (W : Nat) :
    blockProd (fun k => measBitUncompute dim (pos k) (P k)) (List.range W)
      = measWordUncompute dim pos P W := by
  induction W with
  | zero => rfl
  | succ W ih => rw [List.range_succ, blockProd_snoc, ih]; rfl

/-- **★★★★★ THE SHIPPED DEFERRED SWEEPS CLEAR THE OUTPUT WORD — COHERENTLY.**

The frozen unlookup's `measure-all ⨾ correct-all ⨾ reset-all`, applied to an arbitrary superposition
`ψ = ∑ᵢ αᵢ|g i⟩` whose word bits satisfy the per-bit phase constraint, produces the pure density of
`∑ᵢ αᵢ|g i with the whole word cleared⟩`.

⇒ Every amplitude is preserved and every cross-branch coherence survives, through `W` measurements.
This is what the gadget DOES, not merely what it is — the first functional statement about the
shipped unlookup on the density rail.

Route: §2's `sweep_defers` (structural) ⟶ §5a (the fold identity) ⟶ `measWordUncompute_perfect`. -/
theorem shipped_sweep_clears_the_word {ι : Type*} (dim : Nat) (pos : Nat → Nat)
    (U : Nat → BaseUCom dim) (φ : Nat → (Nat → Bool) → Bool) (W : Nat)
    (hlt : ∀ k ∈ List.range W, pos k < dim)
    (hinj : ∀ k ∈ List.range W, ∀ k' ∈ List.range W, k ≠ k' → pos k ≠ pos k')
    (hUproj : ∀ k ∈ List.range W, ∀ k' ∈ List.range W, ∀ b : Bool,
      uc_eval (U k) * proj (pos k') dim b = proj (pos k') dim b * uc_eval (U k))
    (hUH : ∀ k ∈ List.range W, ∀ k' ∈ List.range W,
      uc_eval (U k) * uc_eval (BaseUCom.H (pos k') : BaseUCom dim)
        = uc_eval (BaseUCom.H (pos k') : BaseUCom dim) * uc_eval (U k))
    (hUX : ∀ k ∈ List.range W, ∀ k' ∈ List.range W,
      uc_eval (BaseUCom.X (pos k') : BaseUCom dim) * uc_eval (U k)
        = uc_eval (U k) * uc_eval (BaseUCom.X (pos k') : BaseUCom dim))
    (hP : ∀ j, j < W → ∀ f, uc_eval (U j) * f_to_vec dim f
            = (if φ j f then (-1 : ℂ) else 1) • f_to_vec dim f)
    (hφ : ∀ j, j < W → ∀ k, k < W → ∀ f v, φ j (FormalRV.Framework.update f (pos k) v) = φ j f)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hword : ∀ i ∈ s, ∀ j, j < W → g i (pos j) = φ j (g i)) :
    c_eval
      (Com.useq
        (Com.useq
          (blockProd (fun k => measBlock (pos k)) (List.range W))
          (blockProd (fun k => cifU (pos k) (U k)) (List.range W)))
        (blockProd (fun k => cifU (pos k) (BaseUCom.X (pos k))) (List.range W)))
      ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
    = (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (g i)))
        * (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (g i)))ᴴ := by
  have hstruct := sweep_defers dim pos U (List.range W) List.nodup_range hlt hinj hUproj hUH hUX
  rw [congrFun hstruct _, blockProd_measBit_eq_measWordUncompute dim pos U W]
  exact measWordUncompute_perfect W pos U φ
    (fun j hj => hlt j (List.mem_range.mpr hj))
    (fun j hj k hk hjk => hinj j (List.mem_range.mpr hj) k (List.mem_range.mpr hk) hjk)
    hP hφ s α g hword

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupSweepDeferral.blockProd_measBit_eq_measWordUncompute
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupSweepDeferral.shipped_sweep_clears_the_word
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupSweepDeferral.uc_eval_app1_app1_comm
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupSweepDeferral.sweep_defers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupSweepDeferral.shipped_measure_sweep_is_blockProd
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupSweepDeferral.shipped_reset_sweep_is_blockProd
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupSweepDeferral.shipped_sweep_defers

end

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupSweepDeferral
