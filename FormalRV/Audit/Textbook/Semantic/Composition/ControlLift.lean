import FormalRV.Audit.Textbook.Semantic.Composition.WorkBandLinearity
import FormalRV.QPE.ControlCompileAdequacy

/-!
# `Com.control?` on the phase-free permutation fragment

`WorkBandLinearity.shorWorkClean_wire_of_R2` needs `OuterRelabel dim C_loop g` for the controlled-modmult
loop of `shor`. This module gives `Com.control?` a semantics on the fragment carved out by the
vector-level structural predicate `Relabels` (basis permutations, no phases), defined by recursion
mirroring `Com.control?`'s four arms (`cskip`, `embedU`, `useq` with an existential intermediate relabel,
and `meas => False`). `relabels_control?` lifts a relabel through a control to `Shor.ProgramAdapters.CircPairRail.cifSem q g`,
`outerRelabel_of_relabels` is the arrow back down to `OuterRelabel`, and `outerRelabel_control?` and
`outerRelabel_control?_gate` conclude `OuterRelabel`, the `hrel` slot of `shorWorkClean_wire_of_R2`.
`shorWorkClean_wire_of_controlled_body` plugs the lift into `WorkBandLinearity`'s band-2 rule.

## Scope

This module does not prove the matrix `useq` lift `(P0+P1A)(P0+P1B) = P0+P1(AB)`, the missing step that
`ProgramRow` §13c names for (G2-1); `control_compile_adequate` is used only at `embedU` leaves. The `meas`
arm is unreachable, since `Com.control?` refuses a measured body, as in `freshC_control?`.

## Why `OuterRelabel` alone is not enough (§Z)

The natural statement, "`OuterRelabel dim C g` and `q ∉ support` imply `OuterRelabel dim C' (Shor.ProgramAdapters.CircPairRail.cifSem q g)`",
is false, and `outerRelabel_is_NOT_enough` refutes it. `OuterRelabel` is a conjugation statement
(`U ρ Uᴴ`), so it is blind to a global phase, while a control turns a global phase into a relative one.
The witness is `negI := Z 0 ⨾ X 0 ⨾ Z 0 ⨾ X 0` at `dim = 2`, which is `-I` built inside the base alphabet;
`negI_outerRelabel` and `negI_not_relabels` pin the gap as exactly the global phase. `Relabels` is strictly
stronger than `OuterRelabel`.

## `hfix` is derived

"The body does not move the control wire" is not a side condition: `Com.control? c C = some C'` forces
`c ∉ u.support` at every `embedU` leaf, a unitary fresh at `c` commutes with `pad_u c proj_b`, and that pins
wire `c` after the relabel (`uvec_fixes_wire`, `relabels_fixesWire`). The composition law
`ctrlRelabel_comp` does need it, and `hfix_is_load_bearing` shows so.
-/

namespace FormalRV.QParamSpec.CorpusShorRow.ControlLift

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open FormalRV.Arithmetic
open FormalRV.QParamSpec.CorpusShorRow.WorkBand (OuterRelabel outerRelabel_useq)
open FormalRV.QParamSpec.BasisRail (gateCom)
open Matrix

/-! # §1  The two definitions -/

/-- **THE VECTOR-LEVEL, STRUCTURAL RELABEL PREDICATE**, mirroring `Com.control?`'s four arms.

    It is *deliberately* not `OuterRelabel`.  §6 exhibits a `BaseCom` for which
    `OuterRelabel dim C id` HOLDS, `Com.control? c C = some C'`, and
    `OuterRelabel dim C' (Shor.ProgramAdapters.CircPairRail.cifSem c id)` is **FALSE** — the conjugation form is blind to a
    global phase, and a control TURNS A GLOBAL PHASE INTO A RELATIVE ONE.  So the lift cannot be
    stated with `OuterRelabel` as its hypothesis.  `Relabels` is exactly the strengthening that
    fixes it, and §3 is the arrow back down to `OuterRelabel`. -/
def Relabels {dim : Nat} : BaseCom dim → ((Nat → Bool) → (Nat → Bool)) → Prop
  | Com.cskip,      g => ∀ f, g f = f
  | Com.embedU u,   g => ∀ f, uc_eval u * f_to_vec dim f = f_to_vec dim (g f)
  | Com.useq a b,   g => ∃ g1 g2, Relabels a g1 ∧ Relabels b g2 ∧ ∀ f, g f = g2 (g1 f)
  | Com.meas _ _ _, _ => False

theorem relabels_cskip_iff {dim : Nat} (g : (Nat → Bool) → (Nat → Bool)) :
    Relabels (Com.cskip : BaseCom dim) g ↔ ∀ f, g f = f := Iff.rfl

theorem relabels_embedU_iff {dim : Nat} (u : BaseUCom dim) (g : (Nat → Bool) → (Nat → Bool)) :
    Relabels (Com.embedU u) g ↔ ∀ f, uc_eval u * f_to_vec dim f = f_to_vec dim (g f) := Iff.rfl

theorem relabels_useq_iff {dim : Nat} (a b : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool)) :
    Relabels (Com.useq a b) g
      ↔ ∃ g1 g2, Relabels a g1 ∧ Relabels b g2 ∧ ∀ f, g f = g2 (g1 f) := Iff.rfl

theorem relabels_meas_iff {dim : Nat} (n : Nat) (a b : BaseCom dim)
    (g : (Nat → Bool) → (Nat → Bool)) : Relabels (Com.meas n a b) g ↔ False := Iff.rfl

theorem leafWT_useq_iff {dim : Nat} (a b : BaseCom dim) :
    Com.LeafWT (Com.useq a b) ↔ (Com.LeafWT a ∧ Com.LeafWT b) := Iff.rfl

theorem leafWT_embedU_iff {dim : Nat} (u : BaseUCom dim) :
    Com.LeafWT (Com.embedU u) ↔ UCom.WellTyped dim u := Iff.rfl

/-! # §2  A fresh leaf does not move the control wire — `hfix` is derived, not assumed

The task sketch carries `∀ f, g f c = f c` as a side condition.  It does not have to be assumed:
`Com.control? c C = some C'` already forces `c ∉ u.support` at every `embedU` leaf, and a unitary
that is `is_fresh` at `c` COMMUTES with `pad_u c proj_b` (`pad_u_comm_uc_eval_of_fresh`), which pins
the value of wire `c` after the relabel. -/

theorem uvec_fixes_wire {dim c : Nat} (hc : c < dim) (u : BaseUCom dim)
    (hsupp : c ∉ u.support) (g : (Nat → Bool) → (Nat → Bool))
    (h : ∀ f, uc_eval u * f_to_vec dim f = f_to_vec dim (g f)) :
    ∀ f, g f c = f c := by
  intro f
  have hfr : is_fresh c u := (not_mem_support_iff_is_fresh c u).mp hsupp
  cases hf : f c with
  | false =>
      have hcomm := FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh c u hfr proj0
      have e1 : pad_u dim c proj0 * (uc_eval u * f_to_vec dim f) = f_to_vec dim (g f) := by
        rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
            pad_u_proj0_on_f_to_vec dim c hc f, hf, if_neg (by simp), h f]
      rw [h f, pad_u_proj0_on_f_to_vec dim c hc (g f)] at e1
      cases hg : g f c with
      | false => rfl
      | true =>
          rw [hg, if_pos (by simp)] at e1
          exact absurd e1.symm (f_to_vec_ne_zero dim (g f))
  | true =>
      have hcomm := FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh c u hfr proj1
      have e1 : pad_u dim c proj1 * (uc_eval u * f_to_vec dim f) = f_to_vec dim (g f) := by
        rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
            pad_u_proj1_on_f_to_vec dim c hc f, hf, if_pos (by simp), h f]
      rw [h f, pad_u_proj1_on_f_to_vec dim c hc (g f)] at e1
      cases hg : g f c with
      | true => rfl
      | false =>
          rw [hg, if_neg (by simp)] at e1
          exact absurd e1.symm (f_to_vec_ne_zero dim (g f))

/-- …and the same fact for a WHOLE compiled body, by the `Com.control?` induction. -/
theorem relabels_fixesWire {dim c : Nat} (hc : c < dim) :
    ∀ (C C' : BaseCom dim), Com.control? c C = some C' →
      ∀ g, Relabels C g → ∀ f, g f c = f c := by
  intro C
  induction C with
  | cskip => intro _ _ g hg f; rw [(relabels_cskip_iff g).mp hg f]
  | embedU u =>
      intro C' hC g hg f
      by_cases hm : c ∈ u.support
      · rw [Com.control?_embedU_of_mem c u hm] at hC; exact absurd hC (by simp)
      · exact uvec_fixes_wire hc u hm g ((relabels_embedU_iff u g).mp hg) f
  | useq a b iha ihb =>
      intro C' hC g hg f
      obtain ⟨a', b', ha, hb, rfl⟩ := Com.control?_useq_inv c hC
      obtain ⟨g1, g2, h1, h2, hcomp⟩ := (relabels_useq_iff a b g).mp hg
      rw [hcomp f, ihb b' hb g2 h2 (g1 f), iha a' ha g1 h1 f]
  | meas n a b _ _ => intro _ _ g hg _; exact ((relabels_meas_iff n a b g).mp hg).elim

/-! # §3  `Relabels` ⇒ `OuterRelabel` — the arrow down into the shipped §3 calculus -/

theorem outerRelabel_of_relabels {dim : Nat} :
    ∀ (C : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool)), Relabels C g → OuterRelabel dim C g := by
  intro C
  induction C with
  | cskip =>
      intro g hg f f'
      show f_to_vec dim f * (f_to_vec dim f')ᴴ = _
      rw [(relabels_cskip_iff g).mp hg f, (relabels_cskip_iff g).mp hg f']
  | embedU u =>
      intro g hg f f'
      have h := (relabels_embedU_iff u g).mp hg
      show uc_eval u * (f_to_vec dim f * (f_to_vec dim f')ᴴ) * (uc_eval u)ᴴ = _
      rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product₂ (uc_eval u) (f_to_vec dim f) (f_to_vec dim f'), h f, h f']
  | useq a b iha ihb =>
      intro g hg f f'
      obtain ⟨g1, g2, h1, h2, hcomp⟩ := (relabels_useq_iff a b g).mp hg
      have hs := outerRelabel_useq a b g1 g2 (iha g1 h1) (ihb g2 h2) f f'
      rw [hcomp f, hcomp f']
      exact hs
  | meas n a b _ _ => intro g hg; exact ((relabels_meas_iff n a b g).mp hg).elim

/-! # §4  The lift -/

/-- THE LEAF.  `M := |0⟩⟨0|_c ⊗ I + |1⟩⟨1|_c ⊗ U` sends `|f⟩` to `|Shor.ProgramAdapters.CircPairRail.cifSem c g f⟩`.
    the `c` off branch is killed by §2: `g f c = f c = false`, so `proj1` annihilates `U|f⟩`. -/
theorem relabels_control_embedU {dim c : Nat} (hc : c < dim) (u : BaseUCom dim)
    (hsupp : c ∉ u.support) (hwt : UCom.WellTyped dim u)
    (g : (Nat → Bool) → (Nat → Bool))
    (h : ∀ f, uc_eval u * f_to_vec dim f = f_to_vec dim (g f)) :
    ∀ f, uc_eval (control c u) * f_to_vec dim f = f_to_vec dim (Shor.ProgramAdapters.CircPairRail.cifSem c g f) := by
  intro f
  have hfix := uvec_fixes_wire hc u hsupp g h
  rw [FormalRV.SQIRPort.control_compile_adequate c u hc hsupp hwt,
      Matrix.add_mul, Matrix.mul_assoc, h f,
      pad_u_proj0_on_f_to_vec dim c hc f,
      pad_u_proj1_on_f_to_vec dim c hc (g f), hfix f]
  simp only [Shor.ProgramAdapters.CircPairRail.cifSem]
  cases hf : f c with
  | false => simp
  | true => simp

/-- **`Com.control?` HAS A SEMANTICS.**  A compiled body relabels the basis by
    `Shor.ProgramAdapters.CircPairRail.cifSem c g`.  Four arms, mirroring `Com.control?` exactly. -/
theorem relabels_control? {dim c : Nat} (hc : c < dim) :
    ∀ (C C' : BaseCom dim), Com.control? c C = some C' → Com.LeafWT C →
      ∀ g, Relabels C g → Relabels C' (Shor.ProgramAdapters.CircPairRail.cifSem c g) := by
  intro C
  induction C with
  | cskip =>
      intro C' hC _ g hg
      cases Option.some.inj hC
      refine (relabels_cskip_iff _).mpr (fun f => ?_)
      simp only [Shor.ProgramAdapters.CircPairRail.cifSem]
      cases hf : f c with
      | false => simp
      | true => simp [(relabels_cskip_iff g).mp hg f]
  | embedU u =>
      intro C' hC hwt g hg
      by_cases hm : c ∈ u.support
      · rw [Com.control?_embedU_of_mem c u hm] at hC; exact absurd hC (by simp)
      · rw [Com.control?_embedU_of_not_mem c u hm] at hC
        cases Option.some.inj hC
        exact (relabels_embedU_iff _ _).mpr
          (relabels_control_embedU hc u hm ((leafWT_embedU_iff u).mp hwt) g
            ((relabels_embedU_iff u g).mp hg))
  | useq a b iha ihb =>
      intro C' hC hwt g hg
      obtain ⟨a', b', ha, hb, rfl⟩ := Com.control?_useq_inv c hC
      obtain ⟨hwa, hwb⟩ := (leafWT_useq_iff a b).mp hwt
      obtain ⟨g1, g2, h1, h2, hcomp⟩ := (relabels_useq_iff a b g).mp hg
      have hfix1 : ∀ f, g1 f c = f c := relabels_fixesWire hc a a' ha g1 h1
      refine (relabels_useq_iff a' b' _).mpr
        ⟨Shor.ProgramAdapters.CircPairRail.cifSem c g1, Shor.ProgramAdapters.CircPairRail.cifSem c g2,
         iha a' ha hwa g1 h1, ihb b' hb hwb g2 h2, fun f => ?_⟩
      simp only [Shor.ProgramAdapters.CircPairRail.cifSem]
      cases hf : f c with
      | false => simp [hf]
      | true => simp only [if_true, hcomp f, hfix1 f, hf]
  | meas n a b _ _ => intro _ _ _ g hg; exact ((relabels_meas_iff n a b g).mp hg).elim

/-- **A controlled program's outer relabelling.**  `Com.control? c C = some C'` lifts a
    relabelling of `C` to an `OuterRelabel` of `C'` by `cifSem c g`, with `hfix` DERIVED
    (it is a CONCLUSION, not a hypothesis) and `hrel` at the strength §6 proves is necessary. -/
theorem outerRelabel_control? {dim c : Nat} (C C' : BaseCom dim)
    (g : (Nat → Bool) → (Nat → Bool))
    (hc : c < dim) (h : Com.control? c C = some C')
    (hwt : Com.LeafWT C) (hrel : Relabels C g) :
    OuterRelabel dim C' (Shor.ProgramAdapters.CircPairRail.cifSem c g) ∧ (∀ f, Shor.ProgramAdapters.CircPairRail.cifSem c g f c = f c) := by
  refine ⟨outerRelabel_of_relabels C' _ (relabels_control? hc C C' h hwt g hrel), fun f => ?_⟩
  simp only [Shor.ProgramAdapters.CircPairRail.cifSem]
  cases hf : f c with
  | false => simp [hf]
  | true => simp only [if_true, relabels_fixesWire hc C C' h g hrel f, hf]

/-! # §5  The `Gate` feed — every `FormalRV/Arithmetic/` correctness theorem enters here -/

theorem relabels_gateCom {dim : Nat} : ∀ (G : Gate), Gate.WellTyped dim G →
    Relabels (gateCom dim G) (Gate.applyNat G) := by
  intro G
  induction G with
  | I => intro _; exact (relabels_cskip_iff _).mpr (fun _ => rfl)
  | X q =>
      intro hwt
      exact (relabels_embedU_iff _ _).mpr
        (fun f => uc_eval_toUCom_acts_on_basis dim (Gate.X q) hwt f)
  | CX a b =>
      intro hwt
      exact (relabels_embedU_iff _ _).mpr
        (fun f => uc_eval_toUCom_acts_on_basis dim (Gate.CX a b) hwt f)
  | CCX a b c =>
      intro hwt
      exact (relabels_embedU_iff _ _).mpr
        (fun f => uc_eval_toUCom_acts_on_basis dim (Gate.CCX a b c) hwt f)
  | seq G1 G2 ih1 ih2 =>
      intro hwt
      exact (relabels_useq_iff _ _ _).mpr
        ⟨Gate.applyNat G1, Gate.applyNat G2, ih1 hwt.1, ih2 hwt.2, fun _ => rfl⟩

theorem leafWT_gateCom {dim : Nat} : ∀ (G : Gate), Gate.WellTyped dim G →
    Com.LeafWT (gateCom dim G) := by
  intro G
  induction G with
  | I => intro _; trivial
  | X q => intro hwt; exact BaseUCom.X_well_typed q hwt
  | CX a b => intro hwt; exact BaseUCom.CNOT_well_typed a b hwt.1 hwt.2.1 hwt.2.2
  | CCX a b c =>
      intro hwt
      exact BaseUCom.CCX_well_typed a b c hwt.1 hwt.2.1 hwt.2.2.1 hwt.2.2.2.1
        hwt.2.2.2.2.1 hwt.2.2.2.2.2
  | seq G1 G2 ih1 ih2 => intro hwt; exact ⟨ih1 hwt.1, ih2 hwt.2⟩

/-- **THE CONTROLLED GATE TREE, END TO END.**  Every well-typed `Gate` whose wires avoid
    the control wire compiles, and the compiled term relabels by `Shor.ProgramAdapters.CircPairRail.cifSem c (Gate.applyNat G)`. -/
theorem outerRelabel_control?_gate {dim c : Nat} (hc : c < dim) (G : Gate)
    (hwt : Gate.WellTyped dim G) (C' : BaseCom dim)
    (h : Com.control? c (gateCom dim G) = some C') :
    OuterRelabel dim C' (Shor.ProgramAdapters.CircPairRail.cifSem c (Gate.applyNat G))
      ∧ (∀ f, Shor.ProgramAdapters.CircPairRail.cifSem c (Gate.applyNat G) f c = f c) :=
  outerRelabel_control? (gateCom dim G) C' (Gate.applyNat G) hc h
    (leafWT_gateCom G hwt) (relabels_gateCom G hwt)

/-! # §5b  The join — (G2-1) drops straight into `WorkBandLinearity` §9b

`shorWorkClean_wire_of_R2`'s `hrel` slot is `OuterRelabel dim C2 g` for the LOOP BODY.  §4 supplies
exactly that for a body that is a `Com.control?` COMPILE, with `g` replaced by `Shor.ProgramAdapters.CircPairRail.cifSem c g`.
⇒ the row's residual (R2) becomes an obligation about `Shor.ProgramAdapters.CircPairRail.cifSem c g` — i.e. about the body's
own basis action gated on the exponent wire, which is what the modexp induction speaks in. -/

theorem shorWorkClean_wire_of_controlled_body (dim m bits R q c : Nat)
    (hfit : m ≤ dim) (hq : q < dim) (hc : c < dim)
    (C2 C2' C3 : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool))
    (hctl : Com.control? c C2 = some C2') (hwt : Com.LeafWT C2) (hrel : Relabels C2 g)
    (hR2 : ∀ x ∈ Finset.range (2 ^ m),
      Shor.ProgramAdapters.CircPairRail.cifSem c g (FormalRV.QParamSpec.CorpusShorRow.WorkBand.bandOver
        (FormalRV.QParam.Ex1.bandAssign m bits R) 0 m x) q = false)
    (htail : ∀ ρ : DensityMat dim,
      FormalRV.QParamSpec.BasisZeroAt.ZeroAt dim q ρ →
      FormalRV.QParamSpec.BasisZeroAt.ZeroAt dim q (c_eval C3 ρ)) :
    FormalRV.QParamSpec.BasisZeroAt.ZeroAt dim q
      (c_eval (Com.useq (FormalRV.QParam.Ex1.hBandCom dim 0 m) (Com.useq C2' C3))
        (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
          (FormalRV.QParam.Ex1.bandAssign m bits R))) :=
  FormalRV.QParamSpec.CorpusShorRow.WorkBand.shorWorkClean_wire_of_R2 dim m bits R q hfit hq
    C2' C3 (Shor.ProgramAdapters.CircPairRail.cifSem c g)
    (outerRelabel_control? C2 C2' g hc hctl hwt hrel).1 hR2 htail

/-! # §6  The control that refutes the obvious signature — `OuterRelabel` is not enough

The task sketch proposed `hrel : OuterRelabel dim C g` as the hypothesis.  **That theorem is
FALSE.**  `OuterRelabel` is a CONJUGATION statement, so it is blind to a global phase; a CONTROL
turns a global phase into a RELATIVE one, which `OuterRelabel` of the compiled term can see.

Witness: `negI := Z 0 ⨾ X 0 ⨾ Z 0 ⨾ X 0` on `dim = 2` — `-I` globally, inside the {R, CNOT}
alphabet.  `OuterRelabel 2 (embedU negI) id` HOLDS; `Com.control? 1` accepts it; and
`OuterRelabel 2 (embedU (control 1 negI)) (Shor.ProgramAdapters.CircPairRail.cifSem 1 id)` is **FALSE**. -/

/-- `-I` on two qubits, as a `BaseUCom`: `Z ⨾ X ⨾ Z ⨾ X` at wire 0.  (`ZXZX = -I` on one qubit,
    and `pad_u 0 (-I) = -I` globally.) -/
noncomputable def negI : BaseUCom 2 :=
  UCom.seq (UCom.seq (UCom.seq (BaseUCom.Z 0) (BaseUCom.X 0)) (BaseUCom.Z 0)) (BaseUCom.X 0)

private theorem hz_act (g : Nat → Bool) :
    uc_eval (BaseUCom.Z 0 : BaseUCom 2) * f_to_vec 2 g
      = (if g 0 then (-1 : ℂ) else 1) • f_to_vec 2 g := by
  show pad_u 2 0 (rotation 0 0 Real.pi) * f_to_vec 2 g = _
  rw [f_to_vec_Rz_proved 2 0 (by norm_num) Real.pi g]
  congr 1
  split <;> simp [Complex.exp_pi_mul_I]

private theorem hx_act (g : Nat → Bool) :
    uc_eval (BaseUCom.X 0 : BaseUCom 2) * f_to_vec 2 g
      = f_to_vec 2 (update g 0 (!g 0)) := by
  show pad_u 2 0 (rotation Real.pi 0 Real.pi) * f_to_vec 2 g = _
  rw [rotation_X]
  exact pad_u_σx_on_f_to_vec 2 0 (by norm_num) g

/-- `negI` really is `-I` on every basis state. -/
theorem negI_action (f : Nat → Bool) :
    uc_eval negI * f_to_vec 2 f = -(f_to_vec 2 f) := by
  have hassoc : uc_eval negI * f_to_vec 2 f
      = uc_eval (BaseUCom.X 0 : BaseUCom 2) * (uc_eval (BaseUCom.Z 0 : BaseUCom 2)
          * (uc_eval (BaseUCom.X 0 : BaseUCom 2) * (uc_eval (BaseUCom.Z 0 : BaseUCom 2)
              * f_to_vec 2 f))) := by
    show (uc_eval (BaseUCom.X 0 : BaseUCom 2) * (uc_eval (BaseUCom.Z 0 : BaseUCom 2)
        * (uc_eval (BaseUCom.X 0 : BaseUCom 2) * uc_eval (BaseUCom.Z 0 : BaseUCom 2))))
        * f_to_vec 2 f = _
    simp only [Matrix.mul_assoc]
  rw [hassoc, hz_act f]
  cases hf : f 0 with
  | false =>
      have e0 : update f 0 (!f 0) = update f 0 true := by rw [hf]; rfl
      have e1 : (update f 0 true) 0 = true := by simp [update]
      have e2 : update (update f 0 true) 0 (!(update f 0 true) 0) = f := by
        rw [e1]
        funext j
        by_cases hj : j = 0
        · subst hj; simp [update, hf]
        · simp [update, hj]
      rw [if_neg (by simp), one_smul, hx_act f, e0, hz_act (update f 0 true), e1,
          if_pos rfl, Matrix.mul_smul, hx_act (update f 0 true), e2]
      simp
  | true =>
      have e0 : update f 0 (!f 0) = update f 0 false := by rw [hf]; rfl
      have e1 : (update f 0 false) 0 = false := by simp [update]
      have e2 : update (update f 0 false) 0 (!(update f 0 false) 0) = f := by
        rw [e1]
        funext j
        by_cases hj : j = 0
        · subst hj; simp [update, hf]
        · simp [update, hj]
      rw [if_pos rfl, Matrix.mul_smul, hx_act f, e0, Matrix.mul_smul,
          hz_act (update f 0 false), e1,
          if_neg (by simp), one_smul, Matrix.mul_smul, hx_act (update f 0 false), e2]
      simp

theorem negI_wt : UCom.WellTyped 2 negI :=
  UCom.WellTyped.seq
    (UCom.WellTyped.seq
      (UCom.WellTyped.seq (UCom.WellTyped.app1 (by norm_num))
        (UCom.WellTyped.app1 (by norm_num)))
      (UCom.WellTyped.app1 (by norm_num)))
    (UCom.WellTyped.app1 (by norm_num))

theorem negI_supp : (1 : Nat) ∉ negI.support := by
  simp [negI, BaseUCom.Z, BaseUCom.X, UCom.support]

/-- `OuterRelabel` HOLDS for `negI` at `id` — the conjugation kills the global sign. -/
theorem negI_outerRelabel : OuterRelabel 2 (Com.embedU negI) id := by
  intro f f'
  show uc_eval negI * (f_to_vec 2 f * (f_to_vec 2 f')ᴴ) * (uc_eval negI)ᴴ = _
  rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product₂ (uc_eval negI) (f_to_vec 2 f) (f_to_vec 2 f'),
      negI_action f, negI_action f']
  simp only [id_eq, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg]
  exact neg_neg _

/-- …and `Relabels` genuinely FAILS there.  So `Relabels` is STRICTLY stronger. -/
theorem negI_not_relabels : ¬ Relabels (Com.embedU negI) id := by
  intro h
  have hact := (relabels_embedU_iff negI id).mp h (fun _ => false)
  rw [negI_action] at hact
  have hv : f_to_vec 2 (fun _ => false)
      ⟨funbool_to_nat 2 (fun _ => false), funbool_to_nat_lt 2 (fun _ => false)⟩ 0 = 1 := by
    rw [f_to_vec_apply]; simp
  have hentry := congrArg
    (fun M : Matrix (Fin (2 ^ 2)) (Fin 1) ℂ =>
      M ⟨funbool_to_nat 2 (fun _ => false), funbool_to_nat_lt 2 (fun _ => false)⟩ 0) hact
  simp only [Matrix.neg_apply, id_eq, hv] at hentry
  norm_num at hentry

theorem negI_control? :
    Com.control? 1 (Com.embedU negI) = some (Com.embedU (control 1 negI)) :=
  Com.control?_embedU_of_not_mem 1 negI negI_supp

private def fT : Nat → Bool := fun k => decide (k = 1)
private def fF : Nat → Bool := fun _ => false

private theorem fT1 : fT 1 = true := by simp [fT]
private theorem fF1 : fF 1 = false := by simp [fF]

/-- the compiled term's action on the `c = 1` ON branch is `-|f⟩` … -/
private theorem cneg_on : uc_eval (control 1 negI) * f_to_vec 2 fT = -(f_to_vec 2 fT) := by
  rw [FormalRV.SQIRPort.control_compile_adequate 1 negI (by norm_num) negI_supp negI_wt,
      Matrix.add_mul, Matrix.mul_assoc, negI_action fT,
      pad_u_proj0_on_f_to_vec 2 1 (by norm_num) fT, fT1, if_pos rfl,
      Matrix.mul_neg, pad_u_proj1_on_f_to_vec 2 1 (by norm_num) fT, fT1, if_pos rfl]
  simp

/-- …and on the OFF branch it is `+|f⟩`.  That relative sign is what `OuterRelabel` cannot survive. -/
private theorem cneg_off : uc_eval (control 1 negI) * f_to_vec 2 fF = f_to_vec 2 fF := by
  rw [FormalRV.SQIRPort.control_compile_adequate 1 negI (by norm_num) negI_supp negI_wt,
      Matrix.add_mul, Matrix.mul_assoc, negI_action fF,
      pad_u_proj0_on_f_to_vec 2 1 (by norm_num) fF, fF1, if_neg (by simp),
      Matrix.mul_neg, pad_u_proj1_on_f_to_vec 2 1 (by norm_num) fF, fF1, if_neg (by simp)]
  simp

/-- **THE REFUTATION.**  Every hypothesis of the task's proposed signature holds —
    `1 < 2`, `Com.control? 1 C = some C'`, `Com.LeafWT C`, `OuterRelabel 2 C id`, and even
    `∀ f, id f 1 = f 1` — and the CONCLUSION `OuterRelabel 2 C' (Shor.ProgramAdapters.CircPairRail.cifSem 1 id)` is FALSE. -/
theorem outerRelabel_is_NOT_enough :
    (1 : Nat) < 2
      ∧ Com.control? 1 (Com.embedU negI) = some (Com.embedU (control 1 negI))
      ∧ Com.LeafWT (Com.embedU negI)
      ∧ OuterRelabel 2 (Com.embedU negI) id
      ∧ (∀ f : Nat → Bool, id f 1 = f 1)
      ∧ ¬ OuterRelabel 2 (Com.embedU (control 1 negI)) (Shor.ProgramAdapters.CircPairRail.cifSem 1 id) := by
  refine ⟨by norm_num, negI_control?, negI_wt, negI_outerRelabel, fun _ => rfl, ?_⟩
  intro hbad
  have h := hbad fT fF
  rw [show c_eval (Com.embedU (control 1 negI)) (f_to_vec 2 fT * (f_to_vec 2 fF)ᴴ)
        = uc_eval (control 1 negI) * (f_to_vec 2 fT * (f_to_vec 2 fF)ᴴ)
          * (uc_eval (control 1 negI))ᴴ from rfl,
      FormalRV.Shor.MeasuredANDUncompute.conj_outer_product₂ (uc_eval (control 1 negI)) (f_to_vec 2 fT) (f_to_vec 2 fF),
      cneg_on, cneg_off] at h
  have hcT : Shor.ProgramAdapters.CircPairRail.cifSem 1 id fT = fT := by simp [Shor.ProgramAdapters.CircPairRail.cifSem, fT]
  have hcF : Shor.ProgramAdapters.CircPairRail.cifSem 1 id fF = fF := by simp [Shor.ProgramAdapters.CircPairRail.cifSem, fF]
  rw [hcT, hcF] at h
  have hvT : f_to_vec 2 fT ⟨funbool_to_nat 2 fT, funbool_to_nat_lt 2 fT⟩ 0 = 1 := by
    rw [f_to_vec_apply]; simp
  have hvF : f_to_vec 2 fF ⟨funbool_to_nat 2 fF, funbool_to_nat_lt 2 fF⟩ 0 = 1 := by
    rw [f_to_vec_apply]; simp
  have hprod : (f_to_vec 2 fT * (f_to_vec 2 fF)ᴴ)
      ⟨funbool_to_nat 2 fT, funbool_to_nat_lt 2 fT⟩
      ⟨funbool_to_nat 2 fF, funbool_to_nat_lt 2 fF⟩ = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, hvT, hvF]
    simp
  have hentry : ((-f_to_vec 2 fT) * (f_to_vec 2 fF)ᴴ)
      ⟨funbool_to_nat 2 fT, funbool_to_nat_lt 2 fT⟩
      ⟨funbool_to_nat 2 fF, funbool_to_nat_lt 2 fF⟩
      = (f_to_vec 2 fT * (f_to_vec 2 fF)ᴴ)
      ⟨funbool_to_nat 2 fT, funbool_to_nat_lt 2 fT⟩
      ⟨funbool_to_nat 2 fF, funbool_to_nat_lt 2 fF⟩ := by rw [h]
  rw [Matrix.neg_mul, Matrix.neg_apply, hprod] at hentry
  norm_num at hentry

/-! # §7  The control for `hfix` — the `useq` composition law is false without it -/

/-- the composition law the `useq` arm of §4 runs on. -/
theorem ctrlRelabel_comp (c : Nat) (g1 g2 : (Nat → Bool) → (Nat → Bool))
    (hfix : ∀ f, g1 f c = f c) :
    ∀ f, Shor.ProgramAdapters.CircPairRail.cifSem c g2 (Shor.ProgramAdapters.CircPairRail.cifSem c g1 f) = Shor.ProgramAdapters.CircPairRail.cifSem c (fun x => g2 (g1 x)) f := by
  intro f
  simp only [Shor.ProgramAdapters.CircPairRail.cifSem]
  cases hf : f c with
  | false => simp [hf]
  | true => simp only [if_true, hfix f, hf]

private def badG1 : (Nat → Bool) → (Nat → Bool) := fun f => update f 0 false
private def badG2 : (Nat → Bool) → (Nat → Bool) := fun f => update f 1 true
private def badF : Nat → Bool := fun k => decide (k = 0)

/-- **`hfix` IS LOAD-BEARING.**  Drop it and `ctrlRelabel_comp` is FALSE. -/
theorem hfix_is_load_bearing :
    (¬ ∀ f, badG1 f 0 = f 0)
      ∧ Shor.ProgramAdapters.CircPairRail.cifSem 0 badG2 (Shor.ProgramAdapters.CircPairRail.cifSem 0 badG1 badF)
          ≠ Shor.ProgramAdapters.CircPairRail.cifSem 0 (fun x => badG2 (badG1 x)) badF := by
  constructor
  · intro h
    have hb := h badF
    simp [badG1, badF, update] at hb
  · intro h
    have h1 := congrFun h 1
    simp [Shor.ProgramAdapters.CircPairRail.cifSem, badG1, badG2, badF, update] at h1

/-! # §8  Satisfiability — the rule fires on a named circuit (controlled CNOT at `dim = 3`) -/

theorem cx_wt : Gate.WellTyped 3 (Gate.CX 0 1) := ⟨by norm_num, by norm_num, by norm_num⟩

theorem cx_control? :
    Com.control? 2 (gateCom 3 (Gate.CX 0 1)) = some (Com.embedU (BaseUCom.CCX 2 0 1)) := by
  show Com.control? 2 (Com.embedU (BaseUCom.CNOT 0 1 : BaseUCom 3)) = _
  rw [Com.control?_embedU_of_not_mem 2 _ (by simp [BaseUCom.CNOT]), control_CNOT]

/-- **THE WITNESS.**  `ctrl₂ (CNOT 0 1)` — the shipped 15-gate `CCX 2 0 1` tree — relabels
    the basis PAIRS by `Shor.ProgramAdapters.CircPairRail.cifSem 2 (Gate.applyNat (Gate.CX 0 1))`. -/
theorem witness_cCNOT :
    OuterRelabel 3 (Com.embedU (BaseUCom.CCX 2 0 1))
        (Shor.ProgramAdapters.CircPairRail.cifSem 2 (Gate.applyNat (Gate.CX 0 1)))
      ∧ (∀ f, Shor.ProgramAdapters.CircPairRail.cifSem 2 (Gate.applyNat (Gate.CX 0 1)) f 2 = f 2) :=
  outerRelabel_control?_gate (by norm_num) (Gate.CX 0 1) cx_wt _ cx_control?

private def wOn : Nat → Bool := fun k => decide (k = 0 ∨ k = 2)
private def wOff : Nat → Bool := fun k => decide (k = 0)

/-- **ANTI-VACUITY.**  The witness's relabel is not `id` and not the uncontrolled gate: on
    `wOn` (control set) it FLIPS wire 1; on `wOff` (control clear) it is the identity, while the
    UNcontrolled `CX 0 1` flips wire 1 there too.  So the control genuinely gates. -/
theorem witness_cCNOT_nonvacuous :
    Shor.ProgramAdapters.CircPairRail.cifSem 2 (Gate.applyNat (Gate.CX 0 1)) wOn ≠ wOn
      ∧ Shor.ProgramAdapters.CircPairRail.cifSem 2 (Gate.applyNat (Gate.CX 0 1)) wOff = wOff
      ∧ Gate.applyNat (Gate.CX 0 1) wOff ≠ wOff := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h 1
    simp [Shor.ProgramAdapters.CircPairRail.cifSem, wOn, Gate.applyNat, update] at h1
  · simp [Shor.ProgramAdapters.CircPairRail.cifSem, wOff]
  · intro h
    have h1 := congrFun h 1
    simp [wOff, Gate.applyNat, update] at h1

/-! # §Z The coverage limit, proved — `Relabels` is narrower than `Com.control?`'s domain

An adversarial re-check of this file produced the theorems below, and they are the honest boundary
of everything above: **there are terms the control compiler ACCEPTS about which this file says
nothing at all.**  `negI` is one, for the same phase-blindness reason that made
`outerRelabel_is_NOT_enough` true — `Relabels` is a VECTOR-level statement, so a global phase makes
it FAIL where `OuterRelabel` merely could not be lifted.  A Hadamard leaf is another: not a basis
permutation at all.

⇒ for a body that is a `Gate` tree, `relabels_gateCom` + `leafWT_gateCom` fill the `hrel` slot for
free.  **For every other body shape the downstream obligation is now STRICTLY HARDER than the
`OuterRelabel` hypothesis it replaced**, because `Relabels` is strictly stronger
(`negI_outerRelabel` + `negI_not_relabels` pin the strict containment).  That is the real price of
soundness here, and it is not hidden. -/

/-- `Relabels` fails for `negI` at EVERY relabel, not just at `id`. -/
theorem negI_not_relabels_any :
    ∀ g : (Nat → Bool) → (Nat → Bool), ¬ Relabels (Com.embedU negI) g := by
  intro g h
  set f0 : Nat → Bool := fun _ => false with hf0
  have hact := (relabels_embedU_iff negI g).mp h f0
  rw [negI_action] at hact
  set i : Fin (2 ^ 2) := ⟨funbool_to_nat 2 f0, funbool_to_nat_lt 2 f0⟩ with hi
  have hentry := congrArg (fun M : Matrix (Fin (2 ^ 2)) (Fin 1) ℂ => M i 0) hact
  simp only [Matrix.neg_apply] at hentry
  rw [f_to_vec_apply 2 f0 i 0, f_to_vec_apply 2 (g f0) i 0] at hentry
  have hL : (i : Fin (2 ^ 2)).val = funbool_to_nat 2 f0 := rfl
  rw [if_pos hL] at hentry
  by_cases hc : (i : Fin (2 ^ 2)).val = funbool_to_nat 2 (g f0)
  · rw [if_pos hc] at hentry; norm_num at hentry
  · rw [if_neg hc] at hentry; norm_num at hentry

/-- …and `Com.control?` genuinely ACCEPTS that same term — it is in the compiler's domain. -/
theorem negI_in_domain :
    Com.control? 1 (Com.embedU negI) = some (Com.embedU (control 1 negI))
      ∧ Com.LeafWT (Com.embedU negI) :=
  ⟨negI_control?, negI_wt⟩

/-- a HADAMARD body is also in `Com.control?`'s domain and is not a basis permutation either —
    so the gap is not a curiosity about one hand-built phase circuit. -/
theorem h_in_domain :
    Com.control? 1 (Com.embedU (BaseUCom.H 0 : BaseUCom 2))
      = some (Com.embedU (control 1 (BaseUCom.H 0))) :=
  Com.control?_embedU_of_not_mem 1 _ (by simp [BaseUCom.H])

#print axioms negI_not_relabels_any
#print axioms negI_in_domain
#print axioms h_in_domain

end FormalRV.QParamSpec.CorpusShorRow.ControlLift

namespace FormalRV.QParamSpec.CorpusShorRow.ControlLift
-- §1 the two definitions' equation lemmas
#print axioms relabels_cskip_iff
#print axioms relabels_embedU_iff
#print axioms relabels_useq_iff
#print axioms relabels_meas_iff
#print axioms leafWT_useq_iff
#print axioms leafWT_embedU_iff
-- §2 hfix is DERIVED
#print axioms uvec_fixes_wire
#print axioms relabels_fixesWire
-- §3 arrow down to the shipped predicate
#print axioms outerRelabel_of_relabels
-- §4 THE LIFT
#print axioms relabels_control_embedU
#print axioms relabels_control?
#print axioms outerRelabel_control?
-- §5 the Gate feed
#print axioms relabels_gateCom
#print axioms leafWT_gateCom
#print axioms outerRelabel_control?_gate
#print axioms shorWorkClean_wire_of_controlled_body
-- §6 the refutation of the OuterRelabel-only signature
#print axioms negI_action
#print axioms negI_wt
#print axioms negI_supp
#print axioms negI_outerRelabel
#print axioms negI_not_relabels
#print axioms negI_control?
#print axioms outerRelabel_is_NOT_enough
-- §7 hfix load-bearing
#print axioms ctrlRelabel_comp
#print axioms hfix_is_load_bearing
-- §8 satisfiability witness
#print axioms cx_wt
#print axioms cx_control?
#print axioms witness_cCNOT
#print axioms witness_cCNOT_nonvacuous
end FormalRV.QParamSpec.CorpusShorRow.ControlLift
