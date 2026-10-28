import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.Examples.MeasAdder.Proof
import FormalRV.QParamSpec.Basis.BandProjBasis
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute
import FormalRV.QParamSpec.QParam.QParamLayering
import FormalRV.QParamSpec.Triple.SpecTripleMeasFrame
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.FoldAlgebra

/-!
# Basis actions of measured phase-fixup loops

`actFold` composes per-block basis actions; `phAct pos W` is the basis action of a loop that
returns the position wires `pos 0, …, pos (W - 1)` to `|0⟩` (`phAct_at` on those wires, `phAct_off`
elsewhere). GidneyEkera2021's unlookup phase-up, Gidney2025's power-product release and the shared
parity release (`FullState/Core/ParityRelease`) read their loops through them.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.PPRelease

open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail (pureOf c_eval_x_pure c_eval_cx_pure)
open FormalRV.Examples.MeasAdder (MxLC MxLC_seq')
open FormalRV.Examples.MeasAdder.Spec (Frames)
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.Framework (update update_comm)
open FormalRV.Examples.MeasAdder.Spec (bandMix mxInto_chan_mixture)
open FormalRV.Framework.BaseCom (c_eval c_eval_smul)

/-! ### Folded basis actions -/

/-- the accumulated basis action of the first `m` blocks. -/
def actFold (act : Nat → BasisFn → BasisFn) : Nat → BasisFn → BasisFn
  | 0,     f => f
  | m + 1, f => act m (actFold act m f)

end FormalRV.Audit.Gidney2025.PPRelease

set_option maxRecDepth 8000

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Examples.MeasAdder (MxLC)
open FormalRV.Examples.MeasAdder.Spec (bandMix mxInto_chan_mixture Frames)
open FormalRV.Audit.Gidney2025.PPRelease (actFold)
open FormalRV.QParamSpec.MeasFrame (trace_bandMix)
open Matrix

/-! ### The phase-fixup loop's basis action -/

/-- the basis action: every position wire the loop touches is returned to `|0⟩`. -/
noncomputable def phAct (pos : Nat → Nat) (W : Nat) : BasisFn → BasisFn :=
  actFold (fun i f => update f (pos i) false) W

open FormalRV.Examples.Lookup.SegCohLowering
  (toBaseCom_seq_some toBaseCom_H toBaseCom_X toBaseCom_measure toBaseCom_cif)

theorem phAct_at (pos : Nat → Nat) : ∀ (W : Nat) (f : BasisFn) (i : Nat), i < W →
    phAct pos W f (pos i) = false := by
  intro W
  induction W with
  | zero => intro _ _ h; omega
  | succ m ih =>
      intro f i hi
      show update (phAct pos m f) (pos m) false (pos i) = false
      by_cases he : pos i = pos m
      · rw [he]; exact update_eq _ _ _
      · rw [update_neq _ _ _ _ he]
        refine ih f i ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h
        · exact absurd (by rw [h]) he

theorem phAct_off (pos : Nat → Nat) : ∀ (W : Nat) (f : BasisFn) (w : Nat),
    (∀ m, m < W → w ≠ pos m) → phAct pos W f w = f w := by
  intro W
  induction W with
  | zero => intro _ _ _; rfl
  | succ m ih =>
      intro f w h
      show update (phAct pos m f) (pos m) false w = f w
      rw [update_neq _ _ _ _ (h m (by omega)), ih f w (fun k hk => h k (by omega))]

#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.phAct_at
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.phAct_off

end FormalRV.Audit.GidneyEkera2021.SemanticProof
