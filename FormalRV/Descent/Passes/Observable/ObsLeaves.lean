import FormalRV.Descent.Passes.Observable.ObsCapsule
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCheckedRun
import FormalRV.QParamSpecPPM.PrimitiveRuns.RunCertificateProducer
import FormalRV.QParamSpecPPM.ScopedPackets.SingleZMeasurement

/-!
# The exact leaves are observable capsules

An exact capsule becomes an observable capsule with error zero once its junk is invisible to
data observables and its source command is well formed (`OCapsule.of_exact`).  This module
supplies both for the two exact leaves of the pass chain:

* a checked source run: its command is well formed (`comOK_admitted`), and its junk — the quarter
  and T gadgets' junk maps — acts only on the resource wires the run touches, which the run's
  layout places in `[D, dim)` (`invis_runJunk`);
* a single measurement: a well-formed command and no junk.

A junk map is invisible when it is built from well-formed commands on resource wires
(`invis_c_eval`, through the command's dual), the twirl `mixOn` and a conditional junk on a
resource record.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK)
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.Framework.BaseUCom (WellTyped_seq_iff WellTyped_app1_iff WellTyped_app2_iff)
open FormalRV.QParamSpecPPM.Junk (mixOn)
open FormalRV.QParamSpecPPM.ConditionalCapsule (conditionalJ)
open FormalRV.QParamPPM.QuarterRotEncapsulation
  (qrJunk qrJunkCom mzIntoComC prepYComC measXrecComC)
open Matrix
open scoped ComplexOrder

variable {dim : Nat}

/-! ## Junk invisible to data observables -/

open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt)
open FormalRV.QParamSpecPPM.Junk (ComFresh)

variable {D : Nat}

theorem invis_id : Invis (dim := dim) D id := fun _ _ _ ↦ rfl

theorem Invis.comp {J₂ J₁ : DensityMat dim → DensityMat dim} (h₂ : Invis D J₂)
    (h₁ : Invis D J₁) : Invis D (J₂ ∘ J₁) :=
  fun O hO X ↦ (h₂ O hO _).trans (h₁ O hO X)

theorem invis_c_eval {C : BaseCom dim} (hC : ComOK C) (hf : ∀ w, w < D → ComFresh w C) :
    Invis D (c_eval C) :=
  fun O hO X ↦ by rw [trace_dualC, dualC_resource hC hf hO]

/-- `tr (O · P X P) = tr (O P · X)` for a projector `P` that `O` commutes with. -/
theorem trace_sandwich {O P X : Square dim} (hc : O * P = P * O) (hPP : P * P = P) :
    (O * (P * X * P)).trace = (O * P * X).trace := by
  rw [show O * (P * X * P) = O * P * X * P by simp only [Matrix.mul_assoc],
    trace_mul_comm (O * P * X) P, show P * (O * P * X) = P * O * P * X by
      simp only [Matrix.mul_assoc], ← hc, Matrix.mul_assoc O P P, hPP]

theorem invis_mixOn {a : Nat} (hDa : D ≤ a) (ha : a < dim) : Invis D (mixOn dim a) := by
  intro O hO X
  set S := pad_u dim a σx
  have hc : O * S = S * O := hO a hDa σx
  have hSS : S * S = 1 := by
    rw [pad_u_mul_pad_u, σx_mul_σx, σi_eq_one, pad_u_one ha]
  have e : (O * (S * X * S)).trace = (O * X).trace := by
    rw [show O * (S * X * S) = O * S * X * S by simp only [Matrix.mul_assoc], hc,
      trace_mul_comm (S * O * X) S, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSS, Matrix.one_mul]
  show (O * ((1 / 2 : ℂ) • (X + S * X * S))).trace = (O * X).trace
  rw [Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, e, smul_eq_mul]
  ring

theorem invis_conditionalJ {a : Nat} (hDa : D ≤ a) (ha : a < dim)
    {J : DensityMat dim → DensityMat dim} (hJ : Invis D J) : Invis D (conditionalJ a J) := by
  intro O hO X
  set P := BaseUCom.proj a dim true
  set Q := BaseUCom.proj a dim false
  have hP : O * P = P * O := hO a hDa _
  have hQ : O * Q = Q * O := hO a hDa _
  show (O * (J (P * X * P) + Q * X * Q)).trace = (O * X).trace
  rw [Matrix.mul_add, trace_add, hJ O hO, trace_sandwich hP (BaseUCom.proj_mul_proj a dim true),
    trace_sandwich hQ (BaseUCom.proj_mul_proj a dim false), ← trace_add, ← Matrix.add_mul,
    ← Matrix.mul_add, BaseUCom.proj_true_add_proj_false a dim ha, Matrix.mul_one]

/-- All four wires of a quarter gadget's junk are resources on the device. -/
def ResWires (D dim : Nat) (ws : List Nat) : Prop := ∀ w ∈ ws, D ≤ w ∧ w < dim

theorem comOK_qrJunkCom {A rr r1 : Nat} (hA : A < dim) (hrr : rr < dim) (hr1 : r1 < dim) :
    ComOK (qrJunkCom dim A rr r1) :=
  .useq (.useq (.meas hA (.embedU (UCom.WellTyped.app1 hrr)) .cskip)
      (.meas hrr (.embedU (UCom.WellTyped.app1 hA)) .cskip))
    (.useq (.useq (.embedU (UCom.WellTyped.app1 hA))
        (.useq (.embedU (UCom.WellTyped.app1 hA)) (.embedU (UCom.WellTyped.app1 hA))))
      (.useq (.embedU (UCom.WellTyped.app1 hA))
        (.useq (.meas hA (.embedU (UCom.WellTyped.app1 hr1)) .cskip)
          (.embedU (UCom.WellTyped.app1 hA)))))

theorem fresh_qrJunkCom {A rr r1 : Nat} (hA : D ≤ A) (hrr : D ≤ rr) (hr1 : D ≤ r1) :
    ∀ w, w < D → ComFresh w (qrJunkCom dim A rr r1) := by
  intro w hw
  simp only [qrJunkCom, mzIntoComC, prepYComC, measXrecComC, ComFresh, BaseUCom.is_fresh,
    BaseUCom.X, BaseUCom.H, BaseUCom.Rz, and_true]
  omega

theorem invis_qrJunk {A rr r0 r1 : Nat} (h : ResWires D dim [A, rr, r0, r1]) :
    Invis D (qrJunk dim A rr r0 r1) := by
  have hA := h A (by simp); have hrr := h rr (by simp)
  have hr0 := h r0 (by simp); have hr1 := h r1 (by simp)
  exact (invis_mixOn hr0.1 hr0.2).comp (invis_c_eval (comOK_qrJunkCom hA.2 hrr.2 hr1.2)
    (fresh_qrJunkCom hA.1 hrr.1 hr1.1))

theorem invis_positiveJ {A ar a0 a1 B br b0 b1 : Nat}
    (h : ResWires D dim [A, ar, a0, a1, B, br, b0, b1]) :
    Invis D (FormalRV.QParamPPM.GenericTProduction.positiveJ dim A ar a0 a1 B br b0 b1) := by
  have ha0 := h a0 (by simp)
  exact (invis_conditionalJ ha0.1 ha0.2
    (invis_qrJunk (fun w hw ↦ h w (by simp at hw ⊢; omega)))).comp
    (invis_qrJunk (fun w hw ↦ h w (by simp at hw ⊢; omega)))

theorem invis_negativeJ {A ar a0 a1 B br b0 b1 C cr c0 c1 : Nat}
    (h : ResWires D dim [A, ar, a0, a1, B, br, b0, b1, C, cr, c0, c1]) :
    Invis D (FormalRV.QParamSpecPPM.TFrameClosure.negativeJ dim A ar a0 a1 B br b0 b1 C cr c0
    c1) := by
  have h1 : ResWires D dim [C, cr, c0, c1] := fun w hw ↦ h w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)
  have h2 : ResWires D dim [A, ar, a0, a1, B, br, b0, b1] := fun w hw ↦ h w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)
  unfold FormalRV.QParamSpecPPM.TFrameClosure.negativeJ
  exact (invis_qrJunk h1).comp (invis_positiveJ h2)

open FormalRV.QParamSpecPPM.ContextualAllocation (Placement Cursor) in
/-- A primitive rotation's junk is invisible once the wires it touches are resources. -/
theorem invis_primJunk (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv) (site : GExpr)
    (r : RotSym)
    (h : ResWires D dim (FormalRV.QParamSpecPPM.PrimitiveRotation.touched cfg st env ae site r)) :
    Invis D (FormalRV.QParamSpecPPM.PrimitiveRotation.junk cfg st env ae site dim r) := by
  unfold FormalRV.QParamSpecPPM.PrimitiveRotation.junk
  unfold FormalRV.QParamSpecPPM.PrimitiveRotation.touched at h
  split
  · rename_i hd
    simp only [hd] at h
    exact invis_qrJunk h
  · rename_i hd
    simp only [hd] at h
    split
    · rename_i hn
      simp only [hn, ite_true] at h
      exact invis_negativeJ h
    · rename_i hn
      simp only [hn] at h
      exact invis_positiveJ h
  · exact invis_id

theorem invis_junkFrom : ∀ (steps : List (FormalRV.QParamSpecPPM.ExactRunComposition.Step dim))
    (J : DensityMat dim → DensityMat dim), (∀ s ∈ steps, Invis D s.junk) → Invis D J →
      Invis D (FormalRV.QParamSpecPPM.ExactRunComposition.junkFrom steps J)
  | [], _, _, hJ => hJ
  | s :: ss, J, hs, hJ => by
      show Invis D (FormalRV.QParamSpecPPM.ExactRunComposition.junkFrom ss (s.junk ∘ J))
      exact invis_junkFrom ss _ (fun t ht ↦ hs t (List.mem_cons_of_mem s ht))
        ((hs s (by simp)).comp hJ)

open FormalRV.QParamSpecPPM.ContextualAllocation (Placement Cursor) in
/-- **A checked run's junk is invisible to data observables.** -/
theorem invis_runJunk (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv) (base : GExpr)
    (c : Circ)
    (h : ∀ i ∈ FormalRV.QParamSpecPPM.ScopedCheckedRun.items cfg st base c,
      ResWires D dim (FormalRV.QParamSpecPPM.PrimitiveRotation.touched cfg i.before env ae i.site
        i.rotation)) :
    Invis D (FormalRV.QParamSpecPPM.ScopedCheckedRun.junk cfg st env ae dim base c) := by
  unfold FormalRV.QParamSpecPPM.ScopedCheckedRun.junk
  refine invis_junkFrom _ _ (fun s hs ↦ ?_) invis_id
  simp only [FormalRV.QParamSpecPPM.PrimitiveRunAllocation.stages, List.mem_map] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  exact invis_primJunk _ _ _ _ _ _ (h i hi)

/-! ## The source runs are well formed -/

open FormalRV.QParamSpecPPM.GateDictionary (ValidRunLeaf) in
theorem comOK_leaf {D : Nat} (hD : D ≤ dim) {env : VarEnv} {ae : ArrEnv} {off : Nat} {c : Circ}
    (h : ValidRunLeaf D env ae off c) {C : BaseCom dim} (hC : c.toBaseCom ae dim env off = some C) :
    ComOK C := by
  cases h with
  | skip => simp only [Circ.toBaseCom, Option.some.injEq] at hC; subst hC; exact .cskip
  | x q hq =>
      simp only [Circ.toBaseCom, Option.some.injEq] at hC; subst hC
      exact .embedU (UCom.WellTyped.app1 (by omega))
  | h q hq =>
      simp only [Circ.toBaseCom, Option.some.injEq] at hC; subst hC
      exact .embedU (UCom.WellTyped.app1 (by omega))
  | rz q k hq =>
      simp only [Circ.toBaseCom, Option.some.injEq] at hC; subst hC
      exact .embedU (UCom.WellTyped.app1 (by omega))
  | cx a b ha hb hab =>
      simp only [Circ.toBaseCom, Option.some.injEq] at hC; subst hC
      exact .embedU (UCom.WellTyped.app2 (by omega) (by omega) (by omega))
  | ccx a b t ha hb ht hab hat hbt =>
      simp only [Circ.toBaseCom, Option.some.injEq] at hC; subst hC
      refine .embedU ?_
      simp only [FormalRV.Arithmetic.Gate.toUCom, BaseUCom.CCX, BaseUCom.H, BaseUCom.T,
        BaseUCom.TDAG, BaseUCom.CNOT, WellTyped_seq_iff, WellTyped_app1_iff, WellTyped_app2_iff]
      omega
  | ctrlRz a b k ha hb hab =>
      simp only [Circ.toBaseCom, Option.some.injEq] at hC; subst hC
      refine .embedU ?_
      simp only [BaseUCom.Rz, BaseUCom.CNOT, WellTyped_seq_iff, WellTyped_app1_iff,
        WellTyped_app2_iff]
      omega

open FormalRV.QParamSpecPPM.RunCertificateProducer (Admitted) in
/-- **A checked source run lowers to a well-formed command.** -/
theorem comOK_admitted {D : Nat} (hD : D ≤ dim) {env : VarEnv} {ae : ArrEnv} {off : Nat} :
    ∀ {c : Circ}, Admitted D env ae off c → ∀ {C : BaseCom dim},
      c.toBaseCom ae dim env off = some C → ComOK C := by
  intro c h
  induction h with
  | leaf h => exact fun hC ↦ comOK_leaf hD h hC
  | @seq a b _ _ iha ihb =>
      intro C hC
      simp only [Circ.toBaseCom] at hC
      cases ha : a.toBaseCom ae dim env off with
      | none => simp [ha] at hC
      | some A =>
        cases hb : b.toBaseCom ae dim env off with
        | none => simp [ha, hb] at hC
        | some B =>
          simp only [ha, hb, Option.some.injEq] at hC
          subst hC
          exact .useq (iha ha) (ihb hb)

/-- A measurement's source command is well formed. -/
theorem comOK_measurement (q r : Nat) (hq : q < dim) (hr : r < dim) :
    ComOK (FormalRV.QParamSpecPPM.MeasurementCapsule.command dim q r) :=
  .meas hq (.embedU (UCom.WellTyped.app1 hr)) .cskip

#verify_clean invis_runJunk
#verify_clean comOK_admitted
#verify_clean comOK_measurement

end FormalRV.Descent.Passes
