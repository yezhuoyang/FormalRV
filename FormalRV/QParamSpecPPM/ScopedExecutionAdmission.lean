import FormalRV.QParamSpecPPM.ClosedBranchInterpretation
import FormalRV.QParamSpecPPM.RecordAllocationCapsule
import FormalRV.QParamSpecPPM.AllocatorRecordAdmission
import FormalRV.QParamSpecPPM.AccessContinuation
import FormalRV.QParamSpecPPM.AccessHandleSupport

/-! Join syntax resource certificates to an already proved actual target execution.
The join uses deterministic scoping and allocation, so it cannot certify a different circuit.
Public origins are explicit; private record names are freshened by the existing allocator. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedExecutionAdmission

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc FormalRV.PPM.Prog SSAReservation AccessSummary

structure Resources (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (cb publicCount ancCount privateCount : Nat) : Prop where
  allocation : RecordAllocationCapsule.Capsule p privateCount
  public_records : Within cb publicCount (writes .c env ae p)
  ancillas : Within 0 ancCount (writes .anc env ae p)
  access : AccessSummary.Verified p env ae

/-- A locally applied data frame consumes no fresh handle and preserves admission. -/
theorem Resources.data_frame {p : QParamPPMAST} {env : VarEnv} {ae : ArrEnv}
    {cb publicCount ancCount privateCount : Nat}
    (h : Resources p env ae cb publicCount ancCount privateCount)
    (q : GExpr) (k : PKind) (hq : q.arrSyms = []) :
    Resources (.app (.frameP [⟨q,k,.q⟩]) p) env ae cb publicCount ancCount privateCount := by
  have hf : RecordAllocationCapsule.Capsule (.frameP [⟨q,k,.q⟩]) 0 :=
    ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩
  refine ⟨by simpa only [Nat.zero_add] using
    RecordAllocationCapsule.app hf h.allocation, ?_, ?_, ?_⟩
  · simpa only [writes, destination, Option.map_none, Option.toList_none, List.nil_append]
      using h.public_records
  · simpa only [writes, destination, Option.map_none, Option.toList_none, List.nil_append]
      using h.ancillas
  · apply AccessContinuation.app _ h.access
    simp [AccessSummary.Verified, ResourceUsage.supported, parameterOnly, hq,
      analyze, leaf, ancillaReads]

/-- Bounds cover reads as well as creations, including conditional software frames. -/
theorem Resources.handles {p : QParamPPMAST} {env : VarEnv} {ae : ArrEnv}
    {cb publicCount ancCount privateCount : Nat}
    (h : Resources p env ae cb publicCount ancCount privateCount) (choose : List Nat → Bool) :
    ∀ event ∈ trace choose env ae p,
      let handle := AccessCapacity.handleOf event
      (handle.1 = .anc → handle.2 < ancCount) ∧
      (handle.1 = .c → cb ≤ handle.2 ∧ handle.2 < cb+publicCount) := by
  apply AccessHandleSupport.verified_support h.access
    (fun handle ↦ (handle.1 = .anc → handle.2 < ancCount) ∧
      (handle.1 = .c → cb ≤ handle.2 ∧ handle.2 < cb+publicCount)) _ choose
  intro r x hx
  cases r with
  | anc => simpa using (h.ancillas.2 x hx).2
  | m => simp
  | c => simpa using h.public_records.2 x hx

/-- An execution pin and its physical record certificate. Private slots include resets.
The public interval is a physical placement, not an assumption of preexisting handles. -/
structure Execution (gs : PPMGadgetEnv) (fuel : Nat) (ae : ArrEnv) (dim : Nat)
    (ab mb ma : GExpr) (env : VarEnv) (saved : QParamPPMAST)
    (cb publicCount ancCount privateCount capacity : Nat) (actual : BaseCom dim) where
  out : QParamPPMAST
  width : GExpr
  circuit : Circ
  scoping : ClosedBranchScoping.inlineCallsScoped gs fuel saved = some (out,width)
  fresh : toCircFresh ab mb ma out = some circuit
  denotes : circuit.toBaseCom ae dim env 0 = some actual
  resources : Resources out env ae cb publicCount ancCount privateCount
  records_distinct : (CircuitRecordSSA.writes env ae circuit).Nodup
  records_bounded : ∀ r ∈ CircuitRecordSSA.writes env ae circuit, r < capacity
  private_shape : ∃ privateRecords : List Nat,
    (CircuitRecordSSA.writes env ae circuit).Perm
      (writes .c env ae out ++ privateRecords) ∧
    Within (mb.eval env ae) privateCount privateRecords

/-- A placed interval has distinct zero-origin indices and lossless physical addressing.
This states the offset explicitly; it does not reinterpret printed physical indices. -/
theorem relative_indices {base count : Nat} {xs : List Nat} (h : Within base count xs) :
    Within 0 count (xs.map (fun r ↦ r-base)) ∧
      (xs.map (fun r ↦ r-base)).map (fun r ↦ base+r) = xs := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply List.Nodup.map_on _ h.1
    intro x hx y hy he
    have hxb := (h.2 x hx).1
    have hyb := (h.2 y hy).1
    omega
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    have hb := h.2 x hx
    omega
  · rw [List.map_map]
    calc
      _ = xs.map id := List.map_congr_left ?_
      _ = xs := List.map_id xs
    intro x hx
    have hb := (h.2 x hx).1
    dsimp
    omega

variable {gs : PPMGadgetEnv} {fuel : Nat} {ae : ArrEnv} {dim : Nat}
  {ab mb ma : GExpr} {env : VarEnv} {saved : QParamPPMAST}
  {cb publicCount ancCount privateCount capacity : Nat} {actual : BaseCom dim}

theorem Execution.execution_pin
    (h : Execution gs fuel ae dim ab mb ma env saved
      cb publicCount ancCount privateCount capacity actual) :
    ClosedBranchInterpretation.denoteExact gs fuel ae dim ab mb ma env saved = some actual := by
  simp [ClosedBranchInterpretation.denoteExact,h.scoping,h.fresh,h.denotes]

theorem Execution.read_before_write
    (h : Execution gs fuel ae dim ab mb ma env saved
      cb publicCount ancCount privateCount capacity actual) (choose : List Nat → Bool) :
    Safe [] (trace choose env ae h.out) := h.resources.access.read_before_write choose

theorem Execution.public_indices
    (h : Execution gs fuel ae dim ab mb ma env saved
      cb publicCount ancCount privateCount capacity actual) :
    Within 0 publicCount ((writes .c env ae h.out).map (fun r ↦ r-cb)) ∧
      ((writes .c env ae h.out).map (fun r ↦ r-cb)).map (fun r ↦ cb+r) =
        writes .c env ae h.out := relative_indices h.resources.public_records

theorem Execution.private_indices
    (h : Execution gs fuel ae dim ab mb ma env saved
      cb publicCount ancCount privateCount capacity actual) :
    ∃ indices : List Nat, Within 0 privateCount indices ∧
      (CircuitRecordSSA.writes env ae h.circuit).Perm
        (writes .c env ae h.out ++ indices.map (fun r ↦ mb.eval env ae+r)) := by
  obtain ⟨xs,hperm,hwithin⟩ := h.private_shape
  obtain ⟨hn,he⟩ := relative_indices hwithin
  exact ⟨xs.map (fun r ↦ r-mb.eval env ae),hn,by rwa [he]⟩

/-- Attach admission to any successful semantic endpoint; no new quantum premise is needed. -/
theorem admitted {gs : PPMGadgetEnv} {fuel : Nat} {ae : ArrEnv} {dim : Nat}
    {ab mb ma : GExpr} {env : VarEnv} {saved : QParamPPMAST}
    {cb publicCount ancCount privateCount capacity : Nat} {actual : BaseCom dim}
    (hd : ClosedBranchInterpretation.denoteExact gs fuel ae dim ab mb ma env saved = some actual)
    (hr : ∀ out width, ClosedBranchScoping.inlineCallsScoped gs fuel saved = some (out,width) →
      Resources out env ae cb publicCount ancCount privateCount)
    (hm : closedE mb = true) (hp : cb+publicCount ≤ mb.eval env ae)
    (hv : mb.eval env ae+privateCount ≤ capacity) :
    Nonempty (Execution gs fuel ae dim ab mb ma env saved
      cb publicCount ancCount privateCount capacity actual) := by
  cases hs : ClosedBranchScoping.inlineCallsScoped gs fuel saved with
  | none => simp [ClosedBranchInterpretation.denoteExact, hs] at hd
  | some result =>
    rcases result with ⟨out,width⟩
    have res := hr out width hs
    obtain ⟨⟨c,next,cm⟩,ha⟩ := Option.isSome_iff_exists.mp
      (res.allocation.alloc ab mb ma (.lit 0) (.lit 0) [])
    have hc : toCircFresh ab mb ma out = some c := by simp [toCircFresh,ha]
    have hden : c.toBaseCom ae dim env 0 = some actual := by
      simpa [ClosedBranchInterpretation.denoteExact,hs,hc] using hd
    have layout := AllocatorRecordLayout.check_sound _ _
      (res.allocation.layout (.add mb (.lit 0)) (by simp [closedE,hm]))
    have pub : ∀ r ∈ writes .c env ae out, r < mb.eval env ae :=
      fun r hh ↦ (res.public_records.2 r hh).2.trans_le hp
    have hn : next.eval env ae = privateCount := by
      rw [FreshRecordConsumption.from_zero _ _ _ _ _ _ _ ha, res.allocation.width]
    refine ⟨⟨out,width,c,hs,hc,hden,res,?_,?_,?_⟩⟩
    · exact AllocatorRecordAdmission.distinct ab mb ma (.lit 0) (.lit 0) [] out c next cm
        env ae ha layout res.public_records.1 pub
    · apply AllocatorRecordAdmission.bounded ab mb ma (.lit 0) (.lit 0) [] out c next cm
        env ae capacity ha layout pub
      rwa [hn]
    · obtain ⟨xs,hperm,hwithin⟩ := AllocatorRecordShape.allocated ab mb ma out
        (.lit 0) (.lit 0) [] c next cm ha layout env ae
      refine ⟨xs,hperm,?_⟩
      simpa only [nexpr_eval,Nat.add_zero,res.allocation.width] using hwithin

#verify_clean Resources.data_frame
#verify_clean Resources.handles
#verify_clean relative_indices
#verify_clean Execution.execution_pin
#verify_clean Execution.read_before_write
#verify_clean Execution.public_indices
#verify_clean Execution.private_indices
#verify_clean admitted

end FormalRV.QParamSpecPPM.ScopedExecutionAdmission
