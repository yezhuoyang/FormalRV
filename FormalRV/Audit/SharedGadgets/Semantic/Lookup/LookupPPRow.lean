import FormalRV.Audit.Semantic.Shared.Lookup.PhaseAction
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePowerProductCoh
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PPReleaseCell
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.LookupTableCircuit

/-!
# Lookup circuit lowering and record footprint: the part that reads no program

The declarations of `FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupPPRow` that read no program:
`update_read_ne`, `Frames_write`, `Frames_comp`, `Frames_foldl`, `Frames_ppInnerAct`, `Frames_ppOuterAct`,
`Frames_ppFold`, `Frames_ppPrefixAct` and 3 more. Gidney2025 and GidneyEkera2021 use them.
`FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupPPRow` keeps the rows that read `Gidney2025.prog`.
-/

open FormalRV.QParamSpec.BasisAncillaFreshness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.LookupPP

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.BasisRail (pureOf toBaseCom_unrollAsc)
open FormalRV.Examples.Lookup.SegCohLowering
  (arrAt toBaseCom_seq_some toBaseCom_CX toBaseCom_CCX toBaseCom_X)
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Examples.MeasAdder.Spec (Frames)
open FormalRV.Framework (update update_comm)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppInnerCom ppOuterCom ppFold ppPrefixAct)

/-! ## Compute-stage record footprint.

The retained `Frames Bw` proof shows that record updates above the product workspace
commute with its basis action. Its bounds derive from the source layout. -/

theorem update_read_ne (g : BasisFn) (s : Nat) (b : Bool) (r : Nat) (h : r ≠ s) :
    update g s b r = g r := by
  show (if r = s then b else g r) = g r
  rw [ite_eq_right h]

/-- a map that writes one wire below `Bw`, from a value that only reads wires below `Bw`. -/
theorem Frames_write (Bw w : Nat) (val : BasisFn → Bool) (hw : w < Bw)
    (hval : ∀ (g : BasisFn) (s : Nat) (b : Bool), Bw ≤ s → val (update g s b) = val g) :
    Frames Bw (fun g => update g w (val g)) := by
  intro g s b hs
  show update (update g s b) w (val (update g s b)) = update (update g w (val g)) s b
  rw [hval g s b hs]
  exact update_comm g s w b (val g) (by omega)

theorem Frames_comp {Bw : Nat} {F G : BasisFn → BasisFn} (hF : Frames Bw F) (hG : Frames Bw G) :
    Frames Bw (fun g => G (F g)) := by
  intro g s b hs
  show G (F (update g s b)) = update (G (F g)) s b
  rw [hF g s b hs, hG (F g) s b hs]

theorem Frames_foldl (Bw : Nat) (act : Nat → BasisFn → BasisFn) (m : Nat)
    (h : ∀ i, i < m → Frames Bw (act i)) :
    Frames Bw (fun g => (List.range m).foldl (fun h i => act i h) g) := by
  intro g s b hs
  show (List.range m).foldl (fun h i => act i h) (update g s b)
      = update ((List.range m).foldl (fun h i => act i h) g) s b
  rw [← FormalRV.Audit.Gidney2025.TableLoop.actFold_eq_foldl act m (update g s b),
    ← FormalRV.Audit.Gidney2025.TableLoop.actFold_eq_foldl act m g]
  exact FormalRV.Audit.Gidney2025.PPRelease.Frames_actFold m h g s b hs

/-! ### §4a.  `powerProduct`'s act. -/

theorem Frames_ppInnerAct (Bw addrBase ppBase i s : Nat)
    (h1 : ppBase + (1 + s) + 2 ^ i < Bw) (h3 : addrBase + i < Bw) :
    Frames Bw (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppInnerAct addrBase ppBase i s) := by
  have h2 : ppBase + (1 + s) < Bw := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1
  refine Frames_write Bw _ _ h1 (fun g t b ht => ?_)
  rw [update_read_ne _ _ _ _ (show ppBase + (1 + s) + 2 ^ i ≠ t by omega),
    update_read_ne _ _ _ _ (show ppBase + (1 + s) ≠ t by omega),
    update_read_ne _ _ _ _ (show addrBase + i ≠ t by omega)]

theorem Frames_ppOuterAct (Bw addrBase ppBase k t : Nat) (hik : 1 + t < k)
    (hsep : addrBase + k ≤ ppBase) (hBw : ppBase + 2 ^ k ≤ Bw) :
    Frames Bw (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOuterAct addrBase ppBase t) := by
  have hpow : (2 : Nat) ^ (1 + t) + 2 ^ (1 + t) ≤ 2 ^ k := by
    have : (2:Nat) ^ (1 + t) * 2 ≤ 2 ^ k := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hone : (1 : Nat) ≤ 2 ^ (1 + t) := Nat.one_le_two_pow
  unfold FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOuterAct
  refine Frames_comp (Bw := Bw)
    (F := fun g => update g (ppBase + 2 ^ (1 + t))
      (xor (g (ppBase + 2 ^ (1 + t))) (g (addrBase + (1 + t)))))
    (G := fun h => (List.range (2 ^ (1 + t) - 1)).foldl
      (fun g s => FormalRV.Audit.GidneyEkera2021.SemanticProof.ppInnerAct addrBase ppBase
        (1 + t) s g) h) ?_ ?_
  · refine Frames_write Bw _ _ (by omega) (fun g u b hu => ?_)
    rw [update_read_ne _ _ _ _ (show ppBase + 2 ^ (1 + t) ≠ u by omega),
      update_read_ne _ _ _ _ (show addrBase + (1 + t) ≠ u by omega)]
  · refine Frames_foldl Bw _ (2 ^ (1 + t) - 1) (fun s hs => ?_)
    exact Frames_ppInnerAct Bw addrBase ppBase (1 + t) s (by omega) (by omega)

theorem Frames_ppFold (Bw addrBase ppBase k m : Nat) (hm : m ≤ k - 1) (hk : 0 < k)
    (hsep : addrBase + k ≤ ppBase) (hBw : ppBase + 2 ^ k ≤ Bw) :
    Frames Bw (fun g =>
      FormalRV.Audit.GidneyEkera2021.SemanticProof.ppFold addrBase ppBase m g) := by
  unfold FormalRV.Audit.GidneyEkera2021.SemanticProof.ppFold
  exact Frames_foldl Bw _ m
    (fun t ht => Frames_ppOuterAct Bw addrBase ppBase k t (by omega) hsep hBw)

theorem Frames_ppPrefixAct (Bw addrBase ppBase k : Nat) (hk : 0 < k)
    (hsep : addrBase + k ≤ ppBase) (hBw : ppBase + 2 ^ k ≤ Bw) :
    Frames Bw (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct addrBase ppBase) := by
  have h1 : (2 : Nat) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  unfold FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct
  refine Frames_comp (Bw := Bw) (F := fun g => update g ppBase (!g ppBase))
    (G := fun h => update h (ppBase + 1) (xor (h (ppBase + 1)) (h addrBase))) ?_ ?_
  · refine Frames_write Bw _ _ (by omega) (fun g u b hu => ?_)
    rw [update_read_ne _ _ _ _ (show ppBase ≠ u by omega)]
  · refine Frames_write Bw _ _ (by omega) (fun g u b hu => ?_)
    rw [update_read_ne _ _ _ _ (show ppBase + 1 ≠ u by omega),
      update_read_ne _ _ _ _ (show addrBase ≠ u by omega)]

/-! ## Basis actions and the retained compute-stage footprint. -/

/-- `powerProduct`'s basis act (GE2021's lane, reused verbatim). -/
noncomputable def ppAct (a addrBase ppBase : Nat) : BasisFn → BasisFn :=
  fun f => ppFold addrBase ppBase (a - 1) (ppPrefixAct addrBase ppBase f)

/-- `powerProductRelease`'s basis act. -/
noncomputable def relAct (a addrBase ppBase : Nat) : BasisFn → BasisFn :=
  fun f => FormalRV.Audit.Gidney2025.PPRelease.relUndoAll a addrBase ppBase
    (FormalRV.Audit.Gidney2025.PPRelease.actFold
      (FormalRV.Audit.Gidney2025.PPRelease.relInnerAct ppBase a) a f)

/-- the two unitary prefixes together frame the record register. -/
theorem Frames_ppAct (a addrBase ppBase : Nat) (ha : 0 < a) (hsep : addrBase + a ≤ ppBase) :
    Frames (ppBase + 2 ^ a) (ppAct a addrBase ppBase) := by
  unfold ppAct
  exact Frames_comp (Bw := ppBase + 2 ^ a)
    (F := FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct addrBase ppBase)
    (G := fun g => FormalRV.Audit.GidneyEkera2021.SemanticProof.ppFold addrBase ppBase (a - 1) g)
    (Frames_ppPrefixAct (ppBase + 2 ^ a) addrBase ppBase a ha hsep (le_refl _))
    (Frames_ppFold (ppBase + 2 ^ a) addrBase ppBase a (a - 1) (le_refl _) ha hsep (le_refl _))

end FormalRV.Audit.Gidney2025.LookupPP
