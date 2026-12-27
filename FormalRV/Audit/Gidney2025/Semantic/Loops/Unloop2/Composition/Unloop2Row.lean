import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.State.Loop2FoldState
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.Unloop2StepRow

/-!
# State column of gUnloop2: the loop over the inverse long-division step

This module proves `gUnloop2`'s state column, the loop over the inverse long-division step, as the mirror of
`Loop2Row`. `gUnloop2Step_lower` lowers the step, `u2_bandOffset_is_the_prog_layout` and
`u2_full_band_is_the_prog_record_width` fix the loop's record layout, `MxLC_gUnloop2` and `MxLC_gUnloop2_full`
give the mixture ledger of the first `n` trips and of the block's own declared record band, and `u2Trip_lower`
and `gUnloop2_lower` lower one trip and the whole call to the chain of trips.

## Layout

Trip `u` runs `gUnloop2Step` at `n = cl+u`, so the widths `2*(cl+u)-1` grow and never truncate in `Nat`. Where
`gLoop2`'s layout identity needs a sharp bound (`k+2 ≤ D`, false at `k = D-1`), this one holds for every `k`:
`Σ_{j<k} (2*(cl+j)-1) = k*(2cl+k-2)` for every `cl ≥ 2`, the sum at `k = D-cl` is the block's declared
`(D-cl)*(D+cl-2)`, and the offsets are monotone.

## Framing bound

The `Frames` bound is an arbitrary `B`, not the trip's `cb`. `MxLC_gUnloop2Step` proves its framing facts at
its own record base, and `Frames` is antitone, so those facts do not transport to the loop's smaller base;
`Unloop2StepRow.Frames_u2sMap1` and `Unloop2StepRow.Frames_u2sMap2` are the extracted forms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Unloop2Row

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.BasisMxLCFold
open FormalRV.Examples.MeasAdder (MxLC)
open FormalRV.Examples.MeasAdder.Spec (Frames Frames_comp)
open FormalRV.QParamSpec.BasisRail (gateCom toBaseCom_seq)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExE (comAsc toBaseCom_unrollAsc_lt elab_forRange_at)
open FormalRV.Arithmetic (shiftGate)
open FormalRV.Arithmetic (prepareConstRead prepareMaskedConstRead)
open FormalRV.Audit.Gidney2025.ConstAdders
  (l2P g_addConstNoCarry_lowerAt g_conditionalAddPNC_lowerAt)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets elab_call_lit_args)
open FormalRV.Audit.Gidney2025.Unloop2StepRow
  (u2C u2sCom1 u2sCom2 u2sMap1 u2sMap2 MxLC_gUnloop2Step Frames_u2sMap1 Frames_u2sMap2)

/-! ## §1 The step, lowered

`gLoop2Step` had this (`ConstAdders.gLoop2Step_lower`); `gUnloop2Step` did not, so the inverse
lane could not reach the artifact at all.  Same two callees, in the other order, with the other
constants — `conditionalAddPNC` first here, at the wider `n`. -/

theorem gUnloop2Step_lower (dim m cl modulus dlogBase cb F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 26) env
        (Circ.call "gUnloop2Step"
          [GExpr.lit (m + 2), GExpr.lit cl, GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (u2sCom1 dim dlogBase m cl modulus cb)
          (u2sCom2 dim dlogBase m cl modulus cb)) := by
  have h1 : (Circ.embed (GExpr.lit dlogBase)
        (elabAt gGadgets [] (F + 23) env
          (Circ.call "conditionalAddPNC"
            [GExpr.lit (m + 2), GExpr.lit (3 * (m + 2) + 1), GExpr.lit (u2C m cl modulus),
             GExpr.lit cb]
            MapExpr.idM))).toBaseCom [] dim venv 0
      = some (u2sCom1 dim dlogBase m cl modulus cb) := by
    show (elabAt gGadgets [] (F + 23) env
        (Circ.call "conditionalAddPNC"
          [GExpr.lit (m + 2), GExpr.lit (3 * (m + 2) + 1), GExpr.lit (u2C m cl modulus),
           GExpr.lit cb]
          MapExpr.idM)).toBaseCom [] dim venv (0 + dlogBase) = _
    rw [Nat.zero_add]
    exact g_conditionalAddPNC_lowerAt dim dlogBase (m + 2) (3 * (m + 2) + 1)
      (u2C m cl modulus) cb F env venv
  have h2 : (Circ.embed (GExpr.lit dlogBase)
        (elabAt gGadgets [] (F + 23) env
          (Circ.call "addConstNoCarry"
            [GExpr.lit (m + 1 + 2), GExpr.lit (l2P (m + 2) cl modulus), GExpr.lit (cb + (m + 1))]
            MapExpr.idM))).toBaseCom [] dim venv 0
      = some (u2sCom2 dim dlogBase m cl modulus cb) := by
    show (elabAt gGadgets [] (F + 23) env
        (Circ.call "addConstNoCarry"
          [GExpr.lit (m + 1 + 2), GExpr.lit (l2P (m + 2) cl modulus), GExpr.lit (cb + (m + 1))]
          MapExpr.idM)).toBaseCom [] dim venv (0 + dlogBase) = _
    rw [Nat.zero_add]
    exact g_addConstNoCarry_lowerAt dim dlogBase (m + 1 + 2) (l2P (m + 2) cl modulus)
      (cb + (m + 1)) F env venv
  show (Circ.seq
          (Circ.embed (GExpr.lit dlogBase)
            (elabAt gGadgets [] (F + 23) env
              (Circ.call "conditionalAddPNC"
                [GExpr.lit (m + 2), GExpr.lit (3 * (m + 2) + 1), GExpr.lit (u2C m cl modulus),
                 GExpr.lit cb] MapExpr.idM)))
          (Circ.embed (GExpr.lit dlogBase)
            (elabAt gGadgets [] (F + 23) env
              (Circ.call "addConstNoCarry"
                [GExpr.lit (m + 1 + 2), GExpr.lit (l2P (m + 2) cl modulus),
                 GExpr.lit (cb + (m + 1))] MapExpr.idM)))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _ h1 h2

/-! ## §2 The loop's layout

Trip `u` runs at `n = cl+u`, i.e. at `m = cl+u-2`, owning `2m+3 = 2*(cl+u)-1` slots.

No truncation anywhere, because `cl ≥ 2` makes `2*(u2M cl u)+3` the honest width at every `u`.
That is why every statement below is unconditional in `k`, unlike `gLoop2`'s. -/

def u2M (cl : Nat) : Nat → Nat := fun u => cl + u - 2
def u2W (cl : Nat) : Nat → Nat := fun u => 2 * (u2M cl u) + 3

/-- `omega` treats `u2M cl k` as an atom, so every arithmetic side goal must unfold it first.
Named rather than inlined because `MxLC_gUnloop2Step` takes the `m` explicitly. -/
@[simp] theorem u2M_eq (cl u : Nat) : u2M cl u = cl + u - 2 := rfl

/-- **The trip widths sum to the artifact's own offset.**  `bandOffset` of the first `k` trips is
`k*(2cl+k-2)`, which is the `.prog`'s `u*(2*cl+u-2)` verbatim.

Unconditional in `k` — contrast `Loop2Row.bandOffset_is_the_prog_layout`, which is false past
`k = D-2`.  The difference is the direction: these widths grow. -/
theorem u2_bandOffset_is_the_prog_layout (cl : Nat) (hcl : 2 ≤ cl) :
    ∀ k, bandOffset (u2W cl) k = k * (2 * cl + k - 2) := by
  intro k
  induction k with
  | zero => simp [bandOffset]
  | succ k ih =>
      rw [bandOffset_succ, ih]
      show k * (2 * cl + k - 2) + (2 * (cl + k - 2) + 3) = _
      obtain ⟨s, rfl⟩ : ∃ s, cl = s + 2 := ⟨cl - 2, by omega⟩
      have e1 : 2 * (s + 2) + k - 2 = 2 * s + k + 2 := by omega
      have e2 : 2 * (s + 2) + (k + 1) - 2 = 2 * s + k + 3 := by omega
      have e3 : s + 2 + k - 2 = s + k := by omega
      rw [e1, e2, e3]
      ring

/-- at the artifact's own trip count the offset is the block's declared record width. -/
theorem u2_full_band_is_the_prog_record_width (D cl : Nat) (hcl : 2 ≤ cl) (hclD : cl ≤ D) :
    bandOffset (u2W cl) (D - cl) = (D - cl) * (D + cl - 2) := by
  rw [u2_bandOffset_is_the_prog_layout cl hcl]
  congr 1
  omega

/-! ## §3 The loop's mixture ledger -/

noncomputable def u2F (dlogBase cl modulus : Nat) : Nat → BasisFn → BasisFn :=
  fun u f => u2sMap2 dlogBase (u2M cl u) cl modulus (u2sMap1 dlogBase (u2M cl u) cl modulus f)

noncomputable def u2Cell (dim cl modulus dlogBase cb : Nat) (u : Nat) : BaseCom dim :=
  Com.useq (u2sCom1 dim dlogBase (u2M cl u) cl modulus (cb + bandOffset (u2W cl) u))
           (u2sCom2 dim dlogBase (u2M cl u) cl modulus (cb + bandOffset (u2W cl) u))

/-- **`gUnloop2`'s first `n` trips are a mixture ledger.** -/
theorem MxLC_gUnloop2 (dim D cl modulus dlogBase cb : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb)
    (hdim : cb + (D - cl) * (D + cl - 2) ≤ dim) :
    ∀ n, n ≤ D - cl →
      MxLC dim cb (bandOffset (u2W cl) n)
        (comAsc (u2Cell dim cl modulus dlogBase cb) n)
        (foldMap (u2F dlogBase cl modulus) n) := by
  intro n hn
  have hsepk : ∀ k, k < n → dlogBase + (3 * (u2M cl k) + 12) ≤ cb := by
    intro k hk
    have : u2M cl k = cl + k - 2 := rfl
    omega
  have hfit : ∀ k, k < n →
      cb + bandOffset (u2W cl) k + (2 * (u2M cl k) + 3) ≤ dim := by
    intro k hk
    rw [u2_bandOffset_is_the_prog_layout cl hcl]
    simp only [u2M_eq]
    -- stated on the numbers, not through `bandOffset`: `rw` with the ∀-layout lemma fires at
    --   One instantiation only, which left `bandOffset (u2W cl) k` unrewritten and `omega` stuck.
    have hk1 : (k + 1) * (2 * cl + (k + 1) - 2) ≤ (D - cl) * (2 * cl + (D - cl) - 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hexp : (k + 1) * (2 * cl + (k + 1) - 2)
        = k * (2 * cl + k - 2) + (2 * (cl + k - 2) + 3) := by
      obtain ⟨s, rfl⟩ : ∃ s, cl = s + 2 := ⟨cl - 2, by omega⟩
      have e1 : 2 * (s + 2) + k - 2 = 2 * s + k + 2 := by omega
      have e2 : 2 * (s + 2) + (k + 1) - 2 = 2 * s + k + 3 := by omega
      have e3 : s + 2 + k - 2 = s + k := by omega
      rw [e1, e2, e3]; ring
    have htot : (D - cl) * (2 * cl + (D - cl) - 2) = (D - cl) * (D + cl - 2) := by
      congr 1; omega
    omega

  rw [comAsc_eq_foldl]
  refine MxLC_foldl cb cb (u2Cell dim cl modulus dlogBase cb)
    (u2F dlogBase cl modulus) (u2W cl) (le_refl cb) n ?_ ?_
  · intro k hk
    exact Frames_comp cb (u2sMap1 dlogBase (u2M cl k) cl modulus)
      (u2sMap2 dlogBase (u2M cl k) cl modulus)
      (Frames_u2sMap1 dlogBase (u2M cl k) cl modulus cb (hsepk k hk))
      (Frames_u2sMap2 dlogBase (u2M cl k) cl modulus cb (hsepk k hk))
  · intro k hk
    exact MxLC_gUnloop2Step dim (u2M cl k) cl modulus dlogBase
      (cb + bandOffset (u2W cl) k) (by have := hsepk k hk; omega) (hfit k hk)

/-- **…on the block's own declared record band.** -/
theorem MxLC_gUnloop2_full (dim D cl modulus dlogBase cb : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb)
    (hdim : cb + (D - cl) * (D + cl - 2) ≤ dim) :
    MxLC dim cb ((D - cl) * (D + cl - 2))
      (comAsc (u2Cell dim cl modulus dlogBase cb) (D - cl))
      (foldMap (u2F dlogBase cl modulus) (D - cl)) := by
  have h := MxLC_gUnloop2 dim D cl modulus dlogBase cb hcl hclD hsep hdim (D - cl) (le_refl _)
  rwa [u2_full_band_is_the_prog_record_width D cl hcl hclD] at h

/-! ## §4 The loop, lowered -/

/-- **One trip of `gUnloop2` lowers to the step's own `Com`.** -/
theorem u2Trip_lower (dim m cl modulus dlogBase cb F : Nat)
    (env venv : List (String × Nat))
    (nE clE mdE dbE cbE : GExpr)
    (hnE : nE.eval env [] = m + 2) (hclE : clE.eval env [] = cl)
    (hmdE : mdE.eval env [] = modulus) (hdbE : dbE.eval env [] = dlogBase)
    (hcbE : cbE.eval env [] = cb) :
    (elabAt gGadgets [] (F + 26) env
        (Circ.call "gUnloop2Step" [nE, clE, mdE, dbE, cbE] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (u2sCom1 dim dlogBase m cl modulus cb)
          (u2sCom2 dim dlogBase m cl modulus cb)) := by
  rw [elab_call_lit_args
        (n := "gUnloop2Step") (aenv := []) (f := F + 25) (env := env) rfl
        [nE, clE, mdE, dbE, cbE] rfl]
  simp only [List.map_cons, List.map_nil, hnE, hclE, hmdE, hdbE, hcbE]
  exact gUnloop2Step_lower dim m cl modulus dlogBase cb F env venv

/-- **`gUnloop2`'s call lowers to the chain of its own trips.** -/
theorem gUnloop2_lower (dim D cl modulus dlogBase cb F : Nat)
    (hcl : 2 ≤ cl) (_hclD : cl ≤ D)
    (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 28) env
        (Circ.call "gUnloop2"
          [GExpr.lit D, GExpr.lit cl, GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (comAsc (u2Cell dim cl modulus dlogBase cb) (D - cl)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := gGadgets) (aenv := []) (f := F + 27) (env := env)
        (n := "gUnloop2") (m := MapExpr.idM) (h := rfl)
        [GExpr.lit D, GExpr.lit cl, GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
        (hm := rfl)]
  show (elabAt gGadgets [] (F + 26 + 1) env
      (Circ.forRange "u" (GExpr.lit 0) ((GExpr.lit D).sub (GExpr.lit cl))
        (Circ.call "gUnloop2Step"
          [(GExpr.lit cl).add (GExpr.var "u"), GExpr.lit cl,
           GExpr.lit modulus, GExpr.lit dlogBase,
           (GExpr.lit cb).add ((GExpr.var "u").mul
             ((((GExpr.lit 2).mul (GExpr.lit cl)).add (GExpr.var "u")).sub (GExpr.lit 2)))]
          MapExpr.idM))).toBaseCom [] dim venv 0 = _
  rw [elab_forRange_at gGadgets [] (F + 26) env "u" (GExpr.lit 0)
        ((GExpr.lit D).sub (GExpr.lit cl)) _ (D - cl) rfl]
  refine toBaseCom_unrollAsc_lt [] venv 0 _ (u2Cell dim cl modulus dlogBase cb) (D - cl)
    (fun k hk => ?_)
  have hlay : bandOffset (u2W cl) k = k * (2 * cl + k - 2) :=
    u2_bandOffset_is_the_prog_layout cl hcl k
  show (elabAt gGadgets [] (F + 26) (("u", (GExpr.lit 0).eval env [] + k) :: env)
      (Circ.call "gUnloop2Step"
        [(GExpr.lit cl).add (GExpr.var "u"), GExpr.lit cl,
         GExpr.lit modulus, GExpr.lit dlogBase,
         (GExpr.lit cb).add ((GExpr.var "u").mul
           ((((GExpr.lit 2).mul (GExpr.lit cl)).add (GExpr.var "u")).sub (GExpr.lit 2)))]
        MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq
          (u2sCom1 dim dlogBase (u2M cl k) cl modulus (cb + bandOffset (u2W cl) k))
          (u2sCom2 dim dlogBase (u2M cl k) cl modulus (cb + bandOffset (u2W cl) k)))
  rw [hlay]
  exact u2Trip_lower dim (u2M cl k) cl modulus dlogBase (cb + k * (2 * cl + k - 2)) F
    (("u", (GExpr.lit 0).eval env [] + k) :: env) venv _ _ _ _ _
    (by simp [nexpr_eval, u2M_eq]; omega) rfl rfl rfl (by simp [nexpr_eval])

end FormalRV.Audit.Gidney2025.Unloop2Row
