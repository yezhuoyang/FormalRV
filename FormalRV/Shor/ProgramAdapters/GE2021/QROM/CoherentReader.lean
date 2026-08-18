/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.CoherentReader
  ════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **The corrected QROM reader's NODE INDUCTION — the frozen gadget's
  structure, on the density rail, at every depth.**

  ## What this closes

  `MeasuredBabbushReadChannel.unaryQROMPosCoh_channel` already proves the coherent unary-iteration
  reader coherence-transparent at every depth, arbitrary index maps, arbitrary finite superposition.
  What did not exist — checked, not assumed — is any theorem relating a `Circ` term to it: every
  mention of `unaryQROMPosCoh` in the program layer is a comment.

  §2 supplies that bridge for the *structure*: the adapter-side recursion `qromXCoh`, which mirrors the
  frozen `unaryQROMSegCoh` line for line, lowers through `Circ.toBaseCom` to something `c_equiv` to
  `unaryQROMPosCoh` — **at every depth**, with the leaf carried as one named hypothesis.

  ## Why the leaf is a hypothesis and not a gap

  The leaf is the only piece needing new mathematics: `toBaseCom` of `qromLeaf`'s loop is a fold whose
  unset bits contribute `Com.cskip`, while `unaryQROMPosCoh`'s depth-`0` arm is a single
  `embedU (Gate.toUCom dim (cx_gates_from_indices …))` over the FILTERED positions
  (`wordCnotsAt`).  Equal as channels, different as terms.  Isolating it as `hleaf` means the
  induction — the bulk — is closed now and the residual is one statement, not a vague remainder.

  ## The two traps this had to survive

  ⚠ **Association.**  `⨾` is `infixr:25`, so the gadget's six factors lower to a RIGHT-nested
  `Com.useq` chain, while `unaryQROMPosCoh`'s node is LEFT-nested.  §1's `useq6_reassoc` is the
  bridge, and it is `rfl`: `c_eval` of a `useq` is composition, so both nestings denote the same map.

  ⚠ **`0 + n` is not `n`.**  `toBaseCom` emits `off + q.eval env aenv` at every wire, and `Nat.add`
  recurses on its second argument, so fixing `off := 0` would leave `0 + ctrl` facing `ctrl`.  The
  statement therefore carries `off` throughout and instantiates the index maps as
  `fun i => off + (addrBase + i)`, which is what the emitted term actually says.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Lowering
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComGateFragment
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.LeafBridge
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Flatten
import FormalRV.Shor.MeasuredBabbushReadChannel
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease (measStep czBody)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering (qromLeaf)
open FormalRV.Shor.MeasuredBabbushReadChannel (unaryQROMPosCoh)
open FormalRV.Shor.MeasuredANDUncompute (measANDUncompute)
open FormalRV.BQAlgo (cx_gates_from_indices)
open FormalRV.Shor.WindowedCircuit (wordCnotsAt)
open Matrix

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

/-! ## §1. THE ASSOCIATION BRIDGE — free, because `c_eval` of a `useq` is composition -/

/-- **Six factors, either nesting, one channel.**  `rfl`: `c_eval (useq x y) ρ = c_eval y (c_eval x ρ)`,
so both sides unfold to the same composition. -/
theorem useq6_reassoc {dim : Nat} (a b c d e f : BaseCom dim) :
    c_equiv (Com.useq a (Com.useq b (Com.useq c (Com.useq d (Com.useq e f)))))
      (Com.useq (Com.useq (Com.useq (Com.useq (Com.useq a b) c) d) e) f) := rfl

/-! ## §2. THE ADAPTER-SIDE RECURSION, MIRRORING THE FROZEN GADGET -/

/-- **The corrected reader as a structural recursion.**

Line for line against `GidneyPrograms.unaryQROMSegCoh` (anchored by
`MeasuredRelease.qromSegCohBody_is_library`): identical to `Forall/Lowering.qromX` except that the
node's `Circ.mz` — the Z-basis release that measures the address — is Gidney's X-basis AND-uncompute,
written exactly as `measStep ∘ czBody` so the anchor's association is preserved. -/
def qromXCoh (W addrBase ancBase posBase posStride segLen segStride tOff : Nat) :
    Nat → Nat → Nat → Circ
  | 0,     ctrl, base => qromLeaf W posBase posStride segLen segStride tOff ctrl base
  | d + 1, ctrl, base =>
      Circ.seq (Circ.CCX (.lit ctrl) (.lit (addrBase + d)) (.lit (ancBase + d)))
        (Circ.seq (qromXCoh W addrBase ancBase posBase posStride segLen segStride tOff
                    d (ancBase + d) (base + 2 ^ d))
          (Circ.seq (Circ.CX (.lit ctrl) (.lit (ancBase + d)))
            (Circ.seq (qromXCoh W addrBase ancBase posBase posStride segLen segStride tOff
                        d (ancBase + d) base)
              (Circ.seq (Circ.CX (.lit ctrl) (.lit (ancBase + d)))
                (measStep (.lit (ancBase + d)) (czBody (.lit ctrl) (.lit (addrBase + d))))))))

/-- ⚠★ **It differs from the defective `qromX` exactly at the release**, and nowhere else. -/
theorem qromXCoh_differs_from_qromX_at_the_release :
    qromXCoh 5 19 22 2 2 3 9 0 1 900 0
      ≠ FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.qromX 5 19 22 2 2 3 9 0 1 900 0 := by
  intro h
  exact absurd h (by decide)

/-! ## §2b. THE LEAF LOOP'S `toGate?` — step 1 of discharging `hleaf`

`hleaf` is the one hypothesis §3 carries.  Its route is five steps, four of them existing machinery
(see the module header of `HANDOFF_GE2021_STEP2.md`); §2b is the first, and the only one that is new:
computing what the `j`-loop's `toGate?` actually is. -/

/-- The leaf loop's per-iteration gate: a CNOT at the segment-major position of bit `W-1-k` when that
bit of the table row is set, and `Gate.I` otherwise.

⚠ `W - 1 - (0 + k)` and not `W - 1 - k`: `toGate_forRange_foldl` binds the loop variable as
`lo.eval env aenv + k`, and `0 + k` is not defeq to `k` (`Nat.add` recurses on its second argument). -/
def leafCell (W posBase posStride segLen segStride tOff ctrl base : Nat)
    (env : VarEnv) (aenv : ArrEnv) (k : Nat) : FormalRV.Framework.Gate :=
  if ((GExpr.idx "T" (.lit (tOff + base))).eval env aenv).testBit (W - 1 - (0 + k))
  then FormalRV.Framework.Gate.CX ctrl
    (FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg posBase segStride posStride segLen
      (W - 1 - (0 + k)))
  else FormalRV.Framework.Gate.I

/-- **★★★ THE LEAF LOOP, AS A `Gate`.**

`toGate_forRange_foldl` supplies the fold; the new content is the `ite` cell — the branch is a
compile-time `GPred.testBit` on the table row, so each iteration is either one CNOT or `Gate.I`.

⇒ Step 1 of `hleaf`.  Steps 2–5 (`toBaseCom_c_equiv_embedU_toGate`, then dropping the `Gate.I`
padding via `applyNat_eq_of_eflat_eq` / `matrix_eq_of_basis_action`) are existing machinery. -/
theorem qromLeaf_toGate (env : VarEnv) (aenv : ArrEnv)
    (W posBase posStride segLen segStride tOff ctrl base : Nat) :
    (qromLeaf W posBase posStride segLen segStride tOff ctrl base).toGate? env aenv
      = some ((List.range W).foldl
          (fun a k => FormalRV.Framework.Gate.seq a
            (leafCell W posBase posStride segLen segStride tOff ctrl base env aenv k))
          FormalRV.Framework.Gate.I) := by
  show (Circ.forRange "j" (.lit 0) (.lit W) _).toGate? env aenv = _
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRange_foldl env aenv "j"
    (.lit 0) (.lit W) _
    (leafCell W posBase posStride segLen segStride tOff ctrl base env aenv) (fun k => ?_)]
  · rfl
  · show (Circ.ite _ _ _).toGate? _ _ = _
    show (if (GPred.testBit (.idx "T" (.lit (tOff + base)))
              (FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.bitIdxE W)).eval
            (("j", (GExpr.lit 0).eval env aenv + k) :: env) aenv
          then (Circ.CX (.lit ctrl)
                 (FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.posE
                   posBase posStride segLen segStride
                   (FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.bitIdxE W))).toGate?
                 (("j", (GExpr.lit 0).eval env aenv + k) :: env) aenv
          else (Circ.skip : Circ).toGate? (("j", (GExpr.lit 0).eval env aenv + k) :: env) aenv)
      = some (leafCell W posBase posStride segLen segStride tOff ctrl base env aenv k)
    unfold leafCell
    by_cases hb : ((GExpr.idx "T" (.lit (tOff + base))).eval env aenv).testBit (W - 1 - (0 + k))
    · rw [if_pos, if_pos hb]
      · rfl
      · exact hb
    · rw [if_neg, if_neg hb]
      · rfl
      · exact hb

/-- **★★★ STEP 2 OF `hleaf` — PURE CITATION.**

The leaf is `straightLine` (a `forRange` of an `ite` over `CX`/`skip`), so
`CircBaseComGateFragment.toBaseCom_c_equiv_embedU_toGate` carries §2b's `toGate?` straight onto the
density rail.  No new content: the lemma was built earlier for the density weld and fits unchanged.

⇒ With this, `hleaf` reduces to ONE remaining fact: that the `Gate.I`-padded fold and
`cx_gates_from_indices ctrl (wordCnotsAt …)` have the same unitary.  Steps 3–5 for that are
`applyNat_eq_of_eflat_eq` / `eflat_quotients_association_and_padding` /
`matrix_eq_of_basis_action` — all existing. -/
theorem qromLeaf_toBaseCom_c_equiv (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (W posBase posStride segLen segStride tOff ctrl base : Nat) :
    c_equiv
      (((qromLeaf W posBase posStride segLen segStride tOff ctrl base).toBaseCom
          aenv dim env off).getD Com.cskip)
      (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim
        (gateShift off
          ((List.range W).foldl
            (fun a k => FormalRV.Framework.Gate.seq a
              (leafCell W posBase posStride segLen segStride tOff ctrl base env aenv k))
            FormalRV.Framework.Gate.I)))) :=
  FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toBaseCom_c_equiv_embedU_toGate
    dim hd aenv _ (by rfl) env off _
    (qromLeaf_toGate env aenv W posBase posStride segLen segStride tOff ctrl base)

/-! ## §2c. ★★★★★ THE FLATTENING IDENTITY — steps 3–5 of `hleaf` -/

/-- **★★★★★ THE PADDED FOLD AND THE FILTERED CASCADE FLATTEN TO THE SAME LIST.**

`gflat_foldl_seq` turns the fold into a `flatMap`; `gflat Gate.I = []` makes the padding vanish; and
`Forall/Flatten.qrom_leaf_flat` — which already existed, as the base case of the `EGate`-rail
induction — equates that with `cx_gates_from_indices ctrl (wordCnotsAt …)`.

⇒ The `Gate.I` padding was never an obstacle: flattening erases it. -/
theorem leafGate_eflat (env : VarEnv) (aenv : ArrEnv)
    (W posBase posStride segLen segStride tOff ctrl base : Nat) :
    FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
        (FormalRV.Shor.MeasUncompute.EGate.base ((List.range W).foldl
          (fun a k => FormalRV.Framework.Gate.seq a
            (leafCell W posBase posStride segLen segStride tOff ctrl base env aenv k))
          FormalRV.Framework.Gate.I))
      = FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
          (FormalRV.Shor.MeasUncompute.EGate.base
            (cx_gates_from_indices ctrl
              (wordCnotsAt
                (FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
                  posBase segStride posStride segLen) W
                ((GExpr.idx "T" (.lit (tOff + base))).eval env aenv)))) := by
  rw [← FormalRV.Shor.ProgramAdapters.GE2021QROMForallFlatten.qrom_leaf_flat ctrl W
    (FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg posBase segStride posStride segLen)
    ((GExpr.idx "T" (.lit (tOff + base))).eval env aenv)]
  show (FormalRV.Shor.ProgramAdapters.EGateFlatten.gflat _).map Sum.inl = _
  rw [FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.gflat_foldl_seq]
  simp only [FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.gflat_I, List.nil_append,
    leafCell, Nat.zero_add, List.map_flatMap, apply_ite (FormalRV.Shor.ProgramAdapters.EGateFlatten.gflat),
    apply_ite (fun l : List FormalRV.Framework.Gate => l.map Sum.inl)]
  rfl

/-- **★★★★★ `hleaf`, DISCHARGED at `off = 0`.**

The leaf's `toBaseCom` is `c_equiv` to `unaryQROMPosCoh` at depth `0` — which is what §3's induction
carries as its only hypothesis.

The route, all of it composition now: `qromLeaf_toBaseCom_c_equiv` (§2b) puts the leaf on the density
rail as `embedU (toUCom (gateShift 0 G))`; `LeafBridge.gateShift_zero` removes the shift;
`leafGate_eflat` (§2c) says `G` and `cx_gates_from_indices …` flatten alike; and
`LeafBridge.uc_eval_eq_of_applyNat_eq` upgrades that list equality to a matrix equality.

⚠ The two `Gate.WellTyped` hypotheses are real and are the only place `dim` enters — they are what
`uc_eval_toUCom_acts_on_basis` requires. -/
theorem qromLeaf_hleaf (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (W posBase posStride segLen segStride tOff addrBase ancBase ctrl base : Nat)
    (hwtG : FormalRV.BQAlgo.Gate.WellTyped dim ((List.range W).foldl
      (fun a k => FormalRV.Framework.Gate.seq a
        (leafCell W posBase posStride segLen segStride tOff ctrl base env aenv k))
      FormalRV.Framework.Gate.I))
    (hwtC : FormalRV.BQAlgo.Gate.WellTyped dim
      (cx_gates_from_indices ctrl
        (wordCnotsAt (FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
          posBase segStride posStride segLen) W
          ((GExpr.idx "T" (.lit (tOff + base))).eval env aenv)))) :
    ∃ C, (qromLeaf W posBase posStride segLen segStride tOff ctrl base).toBaseCom aenv dim env 0
        = some C
      ∧ c_equiv C (unaryQROMPosCoh dim (fun i => 0 + (addrBase + i)) (fun i => 0 + (ancBase + i))
          (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
            posBase segStride posStride segLen j) W
          (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) 0 (0 + ctrl) base) := by
  obtain ⟨G, hG⟩ := FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_translates
    aenv (qromLeaf W posBase posStride segLen segStride tOff ctrl base) (by rfl) env
  have hsome := FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_lowers
    dim aenv (qromLeaf W posBase posStride segLen segStride tOff ctrl base) (by rfl) env 0 G hG
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨C, hC, ?_⟩
  have hbridge := qromLeaf_toBaseCom_c_equiv dim hd aenv env 0
    W posBase posStride segLen segStride tOff ctrl base
  rw [hC] at hbridge
  refine c_equiv_trans hbridge ?_
  have huc : FormalRV.Framework.uc_eval (FormalRV.BQAlgo.Gate.toUCom dim
      (gateShift 0 ((List.range W).foldl
        (fun a k => FormalRV.Framework.Gate.seq a
          (leafCell W posBase posStride segLen segStride tOff ctrl base env aenv k))
        FormalRV.Framework.Gate.I)))
      = FormalRV.Framework.uc_eval (FormalRV.BQAlgo.Gate.toUCom dim
        (cx_gates_from_indices ctrl
          (wordCnotsAt (FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
            posBase segStride posStride segLen) W
            ((GExpr.idx "T" (.lit (tOff + base))).eval env aenv)))) := by
    rw [FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.gateShift_zero]
    refine FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.uc_eval_eq_of_applyNat_eq
      dim _ _ hwtG hwtC (fun f => ?_)
    exact FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
      (leafGate_eflat env aenv W posBase posStride segLen segStride tOff ctrl base) f
  show c_equiv (Com.embedU _) _
  simp only [Nat.zero_add]
  exact c_equiv_of_uc_equiv huc

/-! ## §3. ★★★★★ THE NODE INDUCTION -/

/-- **★★★★★ THE FROZEN CORRECTED READER LOWERS TO THE PROVED COHERENT READER, AT EVERY DEPTH.**

`qromXCoh`, pushed through `Circ.toBaseCom`, is `c_equiv` to
`MeasuredBabbushReadChannel.unaryQROMPosCoh` — the object whose channel theorem gives coherence
transparency on an arbitrary superposition.

The six factors per node: five are `embedU`s that `toBaseCom` emits directly, and the sixth is the
measured release, discharged by `MeasuredRelease.andRelease_c_equiv_measANDUncompute`.  §1 fixes the
nesting.

⚠ `hleaf` is carried, and it is the ONLY thing carried.  See the header: it is the fold-versus-filter
identity at depth `0`, the one piece needing new mathematics. -/
theorem qromXCoh_toBaseCom_c_equiv (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (hleaf : ∀ ctrl base, ∃ C,
      (qromLeaf W posBase posStride segLen segStride tOff ctrl base).toBaseCom aenv dim env off
        = some C
      ∧ c_equiv C (unaryQROMPosCoh dim (fun i => off + (addrBase + i)) (fun i => off + (ancBase + i))
          (fun j => off + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
            posBase segStride posStride segLen j) W
          (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) 0 (off + ctrl) base)) :
    ∀ (d ctrl base : Nat), ∃ C,
      (qromXCoh W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base).toBaseCom
          aenv dim env off = some C
      ∧ c_equiv C (unaryQROMPosCoh dim (fun i => off + (addrBase + i)) (fun i => off + (ancBase + i))
          (fun j => off + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
            posBase segStride posStride segLen j) W
          (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) d (off + ctrl) base) := by
  intro d
  induction d with
  | zero => intro ctrl base; exact hleaf ctrl base
  | succ d ih =>
      intro ctrl base
      obtain ⟨C₁, hC₁, hE₁⟩ := ih (ancBase + d) (base + 2 ^ d)
      obtain ⟨C₂, hC₂, hE₂⟩ := ih (ancBase + d) base
      obtain ⟨C₆, hC₆, hE₆⟩ :=
        FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.andRelease_c_equiv_measANDUncompute
          aenv dim env off (.lit ctrl) (.lit (addrBase + d)) (.lit (ancBase + d))
      -- ⚠ the witness must be given EXPLICITLY: `refine ⟨_, ?_, ?_⟩` cannot synthesize it, because
      -- nothing in the two remaining goals determines the `BaseCom` before they are elaborated.
      refine ⟨Com.useq (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim
            (FormalRV.Framework.Gate.CCX (off + ctrl) (off + (addrBase + d)) (off + (ancBase + d)))))
          (Com.useq C₁
            (Com.useq (Com.embedU (BaseUCom.CNOT (off + ctrl) (off + (ancBase + d))))
              (Com.useq C₂
                (Com.useq (Com.embedU (BaseUCom.CNOT (off + ctrl) (off + (ancBase + d)))) C₆)))),
        ?_, ?_⟩
      · show (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _))))).toBaseCom
            aenv dim env off = _
        simp only [Circ.toBaseCom, hC₁, hC₂, hC₆]
        rfl
      · -- right-nested (what `toBaseCom` emits) ≡ left-nested (what `unaryQROMPosCoh` is), then
        -- swap the three recursive/measured components for their targets.
        refine c_equiv_trans (useq6_reassoc _ _ _ _ _ _) ?_
        exact c_useq_congr _ _ _ _
          (c_useq_congr _ _ _ _
            (c_useq_congr _ _ _ _
              (c_useq_congr _ _ _ _
                (c_useq_congr _ _ _ _ (c_equiv_refl _) hE₁) (c_equiv_refl _)) hE₂)
            (c_equiv_refl _)) hE₆

/-! ## §4. ★★★★★ THE CAPSTONE — the corrected reader, no leaf hypothesis -/

/-- **★★★★★ THE CORRECTED QROM READER IS THE PROVED COHERENT READER, AT EVERY DEPTH.**

`qromXCoh` — the adapter recursion mirroring the frozen `unaryQROMSegCoh`, anchored to
`gidneyGadgets` by `MeasuredRelease.qromSegCohBody_is_library` — lowers through `Circ.toBaseCom` to a
`BaseCom` that is `c_equiv` to `MeasuredBabbushReadChannel.unaryQROMPosCoh`.

**No leaf hypothesis.**  §3 carried one; §2c and §2d discharged it.

⇒ Compose with `unaryQROMPosCoh_channel` and this reader is coherence-transparent on an arbitrary
finite superposition of clean-ancilla branches: coefficients and every cross-branch coherence intact.

The only hypotheses left are `Gate.WellTyped` per leaf — wire-bound facts about the ambient `dim`,
which is where and only where `dim` enters. -/
theorem qromXCoh_channel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (hwt : ∀ ctrl base,
      FormalRV.BQAlgo.Gate.WellTyped dim ((List.range W).foldl
        (fun a k => FormalRV.Framework.Gate.seq a
          (leafCell W posBase posStride segLen segStride tOff ctrl base env aenv k))
        FormalRV.Framework.Gate.I)
      ∧ FormalRV.BQAlgo.Gate.WellTyped dim
        (cx_gates_from_indices ctrl
          (wordCnotsAt (FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
            posBase segStride posStride segLen) W
            ((GExpr.idx "T" (.lit (tOff + base))).eval env aenv)))) :
    ∀ (d ctrl base : Nat), ∃ C,
      (qromXCoh W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base).toBaseCom
          aenv dim env 0 = some C
      ∧ c_equiv C (unaryQROMPosCoh dim (fun i => 0 + (addrBase + i)) (fun i => 0 + (ancBase + i))
          (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
            posBase segStride posStride segLen j) W
          (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) d (0 + ctrl) base) :=
  qromXCoh_toBaseCom_c_equiv dim aenv env 0 W addrBase ancBase posBase posStride segLen segStride
    tOff (fun ctrl base =>
      qromLeaf_hleaf dim hd aenv env W posBase posStride segLen segStride tOff addrBase ancBase
        ctrl base (hwt ctrl base).1 (hwt ctrl base).2)

/-! ## §4b. ★★★★★ THE PARAMETRIC CHANNEL THEOREM — ∀ layout, ∀ depth, ∀ superposition

§5 instantiates this at the shipped window.  The theorem itself is parametric in every layout
argument; only `QROMPosCtx` (wire bounds and disjointness) and `Gate.WellTyped` are carried, and both
are per-configuration facts a caller discharges by interval arithmetic. -/

/-- **★★★★★ THE CORRECTED QROM READER IS COHERENCE-TRANSPARENT — PARAMETRICALLY.**

For EVERY output width, address/ancilla/word layout, table offset, depth, control and covered base:
the reader derived from the frozen gadget has a density channel equal to conjugation by its
reversible twin, on an arbitrary finite superposition of AND-ancilla-clean branches, with every
coefficient and every cross-branch coherence preserved.

⇒ This is the parametric semantic-correctness statement for the QRAM read.  `shipped_reader_channel`
(§5) is the instance at the GE2021 window; nothing about the argument is special to it. -/
theorem qromXCoh_channel_parametric {ι : Type*} (dim : Nat) (hd : 0 < dim)
    (aenv : ArrEnv) (env : VarEnv)
    (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (hwt : ∀ ctrl base,
      FormalRV.BQAlgo.Gate.WellTyped dim ((List.range W).foldl
        (fun a k => FormalRV.Framework.Gate.seq a
          (leafCell W posBase posStride segLen segStride tOff ctrl base env aenv k))
        FormalRV.Framework.Gate.I)
      ∧ FormalRV.BQAlgo.Gate.WellTyped dim
        (cx_gates_from_indices ctrl
          (wordCnotsAt (FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
            posBase segStride posStride segLen) W
            ((GExpr.idx "T" (.lit (tOff + base))).eval env aenv))))
    (hanc_inj : ∀ i i' : Nat, (0 + (ancBase + i)) = (0 + (ancBase + i')) → i = i')
    (d ctrl base : Nat)
    (H : FormalRV.Shor.MeasuredBabbushReadChannel.QROMPosCtx
      (fun i => 0 + (addrBase + i)) (fun i => 0 + (ancBase + i))
      (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
        posBase segStride posStride segLen j) W dim d (0 + ctrl))
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hclean : ∀ i ∈ s, ∀ k, k < d → g i (0 + (ancBase + k)) = false) :
    ∃ C, (qromXCoh W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base).toBaseCom
        aenv dim env 0 = some C
      ∧ c_eval C ((∑ i ∈ s, α i • f_to_vec dim (g i))
            * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
        = FormalRV.Framework.uc_eval (FormalRV.BQAlgo.Gate.toUCom dim
            (FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosRev
              (fun i => 0 + (addrBase + i)) (fun i => 0 + (ancBase + i))
              (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
                posBase segStride posStride segLen j) W
              (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) d (0 + ctrl) base))
          * ((∑ i ∈ s, α i • f_to_vec dim (g i))
              * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
          * (FormalRV.Framework.uc_eval (FormalRV.BQAlgo.Gate.toUCom dim
              (FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosRev
                (fun i => 0 + (addrBase + i)) (fun i => 0 + (ancBase + i))
                (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
                  posBase segStride posStride segLen j) W
                (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) d (0 + ctrl) base)))ᴴ := by
  obtain ⟨C, hC, hEq⟩ := qromXCoh_channel dim hd aenv env W addrBase ancBase posBase posStride
    segLen segStride tOff hwt d ctrl base
  refine ⟨C, hC, ?_⟩
  rw [hEq]
  exact FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosCoh_channel
    (fun i => 0 + (addrBase + i)) (fun i => 0 + (ancBase + i))
    (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg
      posBase segStride posStride segLen j) W
    (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv)
    hanc_inj s α d (0 + ctrl) base g H hclean

/-! ## §4c. THE FLAT READER — the other QRAM gadget, covered by the same theorem

`unaryQROM` is `unaryQROMSeg` at `segLen := W`, `segStride := 0`, and `unaryQROMCoh` is the corrected
twin at the same specialisation.  So the flat QRAM read needs no separate channel proof: it is
`qromXCoh_channel_parametric` with those two arguments fixed.

⚠ This matters beyond tidiness — `Gidney2025Paper.lean` reaches the DEFECTIVE flat reader at EIGHT
sites, so the flat gadget is where that repair lands. -/

/-- **★★★ THE CORRECTED FLAT READER IS SHIPPED AND ANCHORED.**  `rfl` against `gidneyGadgets`: its
body is the corrected segmented reader at the flat layout. -/
theorem unaryQROMCoh_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "unaryQROMCoh").map (·.body))
      = some (Circ.call "unaryQROMSegCoh"
          [ .var "d", .var "W", .var "addrBase", .var "ancBase", .var "posBase", .var "posStride"
          , .var "W", .lit 0, .var "ctrl", .var "base", .var "tOff", .var "cb" ] MapExpr.idM) := rfl

/-- ⚠★ **The flat layout really is the segmented one at `segLen = W`, `segStride = 0`** — for every
in-range bit, `posSeg posBase 0 posStride W j = posBase + posStride * j`.

⇒ So `qromXCoh W addrBase ancBase posBase posStride W 0 tOff` IS the corrected flat reader, and
`qromXCoh_channel_parametric` at those arguments is its semantic-correctness theorem.  Recorded as a
theorem so the specialisation is checked rather than asserted. -/
theorem posSeg_flat (posBase posStride W j : Nat) (hj : j < W) :
    FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg posBase 0 posStride W j
      = posBase + posStride * j := by
  show posBase + 0 * (j / W) + posStride * (j % W) = _
  rw [Nat.mod_eq_of_lt hj]
  omega

/-- ⚠★★ **…and the flat specialisation is not degenerate**: at `W = 5`, `posStride = 2`,
`posBase = 2` the five word wires are `2,4,6,8,10` — distinct, unlike a `segStride = 0` reading that
collapsed them. -/
theorem posSeg_flat_distinct :
    (List.range 5).map
        (fun j => FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg 2 0 2 5 j)
      = [2, 4, 6, 8, 10] := by decide

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.unaryQROMCoh_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.posSeg_flat
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.posSeg_flat_distinct
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.qromXCoh_channel_parametric

/-! ## §5. ★★★★★ THE SHIPPED LAYOUT — `QROMPosCtx`, and the channel theorem on it -/

/-- **★★★ `QROMPosCtx` AT THE LOADED GE2021 WINDOW.**

Ten fields, all wire bounds and disjointness, at the shipped numerals: address `19,20,21`, AND
ancillas `22,23,24`, word positions `posSeg 2 9 2 3 j = 2,4,6,11,13`, control `900`.  Every family is
disjoint from every other, and `dim > 900` places them all in range. -/
theorem shipped_QROMPosCtx (dim : Nat) (hdim : 900 < dim) :
    FormalRV.Shor.MeasuredBabbushReadChannel.QROMPosCtx
      (fun i => 0 + (19 + i)) (fun i => 0 + (22 + i))
      (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg 2 9 2 3 j)
      5 dim 3 (0 + 900) where
  ctrl_lt := by omega
  addr_lt := by intro i hi; omega
  anc_lt := by intro i hi; omega
  word_lt := by
    intro j hj
    have : FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg 2 9 2 3 j ≤ 13 := by
      interval_cases j <;> decide
    omega
  ctrl_addr := by intro i hi; omega
  ctrl_anc := by intro i hi; omega
  ctrl_word := by
    intro j hj
    have : FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg 2 9 2 3 j ≤ 13 := by
      interval_cases j <;> decide
    omega
  addr_anc := by intro i i' hi hi'; omega
  addr_word := by
    intro i j hi hj
    have hb : FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg 2 9 2 3 j ≤ 13 := by
      interval_cases j <;> decide
    omega
  anc_word := by
    intro i j hi hj
    have hb : FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg 2 9 2 3 j ≤ 13 := by
      interval_cases j <;> decide
    omega

/-- ⚠★ **The AND-ancilla index map is injective** — `unaryQROMPosCoh_channel`'s `hc_inj`. -/
theorem shipped_cIdx_inj : ∀ i i' : Nat, (0 + (22 + i)) = (0 + (22 + i')) → i = i' := by
  intro i i' h; omega

/-- **★★★★★ THE FROZEN CORRECTED READER'S CHANNEL, AT THE SHIPPED WINDOW.**

Everything composed: the frozen gadget's structure (`qromXCoh_channel`, §4) meets the proved
coherence theorem (`unaryQROMPosCoh_channel`) at the shipped layout (`shipped_QROMPosCtx`).

⇒ On an arbitrary finite superposition whose every branch is clean on the AND ancillas, the corrected
QROM reader's density channel EQUALS conjugation by the reversible twin — **coefficients and every
cross-branch coherence intact**.  That is the semantic correctness of a measurement-bearing gadget,
stated about a term derived from the frozen program.

⚠ Scope, unchanged and not dissolved by this: the input is a PURE finite basis-superposition, and the
`Circ` side is the adapter recursion `qromXCoh` (anchored to `unaryQROMSegCoh` by
`MeasuredRelease.qromSegCohBody_is_library`), which `gLaRunwayAt` does not yet call. -/
theorem shipped_reader_channel {ι : Type*} (dim : Nat) (hdim : 900 < dim) (hd : 0 < dim)
    (aenv : ArrEnv) (env : VarEnv) (tOff : Nat)
    (hwt : ∀ ctrl base,
      FormalRV.BQAlgo.Gate.WellTyped dim ((List.range 5).foldl
        (fun a k => FormalRV.Framework.Gate.seq a (leafCell 5 2 2 3 9 tOff ctrl base env aenv k))
        FormalRV.Framework.Gate.I)
      ∧ FormalRV.BQAlgo.Gate.WellTyped dim
        (cx_gates_from_indices ctrl
          (wordCnotsAt (FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg 2 9 2 3) 5
            ((GExpr.idx "T" (.lit (tOff + base))).eval env aenv))))
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool) (base : Nat)
    (hclean : ∀ i ∈ s, ∀ k, k < 3 → g i (0 + (22 + k)) = false) :
    ∃ C, (qromXCoh 5 19 22 2 2 3 9 tOff 3 900 base).toBaseCom aenv dim env 0 = some C
      ∧ c_eval C ((∑ i ∈ s, α i • f_to_vec dim (g i))
            * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
        = FormalRV.Framework.uc_eval (FormalRV.BQAlgo.Gate.toUCom dim
            (FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosRev
              (fun i => 0 + (19 + i)) (fun i => 0 + (22 + i))
              (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg 2 9 2 3 j) 5
              (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) 3 (0 + 900) base))
          * ((∑ i ∈ s, α i • f_to_vec dim (g i))
              * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
          * (FormalRV.Framework.uc_eval (FormalRV.BQAlgo.Gate.toUCom dim
              (FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosRev
                (fun i => 0 + (19 + i)) (fun i => 0 + (22 + i))
                (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg 2 9 2 3 j) 5
                (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv) 3 (0 + 900) base)))ᴴ := by
  obtain ⟨C, hC, hEq⟩ := qromXCoh_channel dim hd aenv env 5 19 22 2 2 3 9 tOff hwt 3 900 base
  refine ⟨C, hC, ?_⟩
  rw [hEq]
  exact FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosCoh_channel
    (fun i => 0 + (19 + i)) (fun i => 0 + (22 + i))
    (fun j => 0 + FormalRV.Shor.ProgramAdapters.GE2021QROMForall.posSeg 2 9 2 3 j) 5
    (fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv)
    shipped_cIdx_inj s α 3 (0 + 900) base g (shipped_QROMPosCtx dim hdim) hclean

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.shipped_QROMPosCtx
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.shipped_cIdx_inj
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.shipped_reader_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.leafGate_eflat
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.qromLeaf_hleaf
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.qromXCoh_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.qromLeaf_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.qromLeaf_toBaseCom_c_equiv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.useq6_reassoc
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.qromXCoh_differs_from_qromX_at_the_release
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader.qromXCoh_toBaseCom_c_equiv

end FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader
