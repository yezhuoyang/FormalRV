/-
  FormalRV.QEC.Kernel.Refinement
  ──────────────────────────────
  **THE KERNEL REFINES THE COMPILER'S PROTOCOL — so its guarantees INHERIT downward.**

  `ResourceKernel.lean` is a stronger checker than `LasProtocol`, but on its own that only means
  there are now two artifacts.  This module proves they are the SAME artifact at two levels of
  detail: every trace the resource kernel accepts translates to a phase list the existing protocol
  verifier accepts.

      run M s ops = some s'   ⟹   lasWellFormed (toPhases ax ops) = true

  That is the `ConcreteRoute ⊑ RouteSpec` step of the classical layered-OS argument
  (seL4 / CertiKOS): the concrete implementation may schedule, place and route however it likes,
  and the abstract specification is still satisfied.  Its practical consequence here is that the
  compiler in `FormalRV/QEC/Parametric/` does not have to be re-verified — anything the kernel
  admits is already protocol-conformant by this theorem.

  ## The abstraction function

  `LasProtocol.LasState` is three Booleans: `held`, `merging`, `ok`.  The kernel's state carries
  regions and a device.  The abstraction simply forgets the geometry:

      absState s = ⟨s.grant.isSome, s.merging, true⟩

  `ok := true` is not an assumption — §2 PROVES the folded protocol state has `ok = true`, i.e. the
  kernel never emits a phase list that trips any of `LasProtocol`'s six rejections.

  ## ★ AND THE REFINEMENT IS STRICT

  A refinement that is an equivalence would mean the kernel bought nothing.  §4 exhibits a phase
  list `LasProtocol` ACCEPTS and the kernel REFUSES (the empty merge, `Adversarial` attack 3), so
  the containment is proper.  §5 carries the resource half: every routing width the compiler tallies
  is backed by a region that actually fitted on the device.

  ## ⚠ THE AXIS IS NOT READ

  `toPhases` takes the merge axis as a parameter and every theorem below is proved `∀ ax`.  That is
  deliberate and is a limitation being recorded, not hidden: `lasWellFormed` never inspects the
  axis, and the resource kernel is likewise axis-agnostic because it reasons about SPACE, not about
  Pauli type.  Whether a merge's axis is the CSS-legal one is a separate obligation, discharged
  nowhere in this file — see `Parametric/CssAxis.lean`.
-/
import FormalRV.QEC.Kernel.ResourceKernel

namespace FormalRV.QEC.Kernel

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric

/-! ## §1. The translation, and the abstraction function. -/

/-- One kernel operation as compiler phases.  `alloc`/`free` are invisible to `LSPhase`: patch
allocation is not part of that vocabulary, which is itself a gap this layer records. -/
def toPhasesOp (ax : PKind) : QECOp → List LSPhase
  | .alloc _ => []
  | .free => []
  | .request g => [.request ⟨none, 0, g.length⟩]
  | .merge ps => [.merge ax (ps.map (fun i => IdxExpr.lit i))]
  | .extract r => [.extract r]
  | .split => [.split]
  | .release => [.release ⟨none, 0, 0⟩]
  | .decode _ => []
  | .magic _ _ => []

/-- A kernel trace as a compiler phase list. -/
def toPhases (ax : PKind) : List QECOp → List LSPhase
  | [] => []
  | op :: ops => toPhasesOp ax op ++ toPhases ax ops

theorem toPhases_cons (ax : PKind) (op : QECOp) (ops : List QECOp) :
    toPhases ax (op :: ops) = toPhasesOp ax op ++ toPhases ax ops := rfl

/-- **THE ABSTRACTION FUNCTION.**  Forget the geometry; keep the protocol flags. -/
def absState (s : Kern) : LasProtocol.LasState := ⟨s.grant.isSome, s.merging, true⟩

theorem absState_empty : absState emptyKern = LasProtocol.initState := rfl

/-! ## §2. ★ THE SIMULATION LEMMA.

One accepted kernel step drives the protocol scanner to the abstraction of the successor state —
and, crucially, leaves `ok = true`.  Every arm is forced by the corresponding kernel guard, which
is why the guards had to mention `grant.isSome` and `merging` at all. -/

theorem step_simulates (M : Device) (ax : PKind) (s s' : Kern) (op : QECOp)
    (hstep : step M s op = some s') :
    (toPhasesOp ax op).foldl LasProtocol.step (absState s) = absState s' := by
  cases op with
  | magic k n =>
      simp only [step] at hstep
      cases hstep
      rfl
  | decode r =>
      simp only [step] at hstep
      cases hstep
      rfl
  | alloc r =>
      simp only [step] at hstep
      by_cases hg : canAlloc M s r = true
      · rw [if_pos hg] at hstep; cases hstep; rfl
      · rw [if_neg hg] at hstep; simp at hstep
  | free =>
      simp only [step] at hstep
      by_cases hf : canFree s = true
      · rw [if_pos hf] at hstep; cases hstep; rfl
      · rw [if_neg hf] at hstep; simp at hstep
  | request g =>
      simp only [step] at hstep
      by_cases hq : canRequest M s g = true
      · rw [if_pos hq] at hstep
        cases hstep
        simp only [canRequest, Bool.and_eq_true, Option.isNone_iff_eq_none] at hq
        show LasProtocol.step (absState s) (LSPhase.request ⟨none, 0, g.length⟩) = _
        simp only [absState, LasProtocol.step, hq.1.1, Option.isSome_none]
        rfl
      · rw [if_neg hq] at hstep; simp at hstep
  | merge ps =>
      simp only [step] at hstep
      by_cases hc : canMerge s ps = true
      · rw [if_pos hc] at hstep
        cases hstep
        simp only [canMerge, Bool.and_eq_true, Bool.not_eq_true'] at hc
        show LasProtocol.step (absState s) (LSPhase.merge ax (ps.map (fun i => IdxExpr.lit i))) = _
        simp only [absState, LasProtocol.step, hc.1.1.1, hc.1.1.2]
        rfl
      · rw [if_neg hc] at hstep; simp at hstep
  | extract r =>
      simp only [step] at hstep
      by_cases he : canExtract s r = true
      · rw [if_pos he] at hstep
        cases hstep
        simp only [canExtract, Bool.and_eq_true, decide_eq_true_eq] at he
        show LasProtocol.step (absState s) (LSPhase.extract r) = _
        simp only [absState, LasProtocol.step, he.1, he.2]
        rfl
      · rw [if_neg he] at hstep; simp at hstep
  | split =>
      simp only [step] at hstep
      by_cases hm : s.merging = true
      · rw [if_pos hm] at hstep
        cases hstep
        show LasProtocol.step (absState s) LSPhase.split = _
        simp only [absState, LasProtocol.step, hm]
        rfl
      · rw [if_neg hm] at hstep; simp at hstep
  | release =>
      simp only [step] at hstep
      by_cases hr : canRelease s = true
      · rw [if_pos hr] at hstep
        cases hstep
        simp only [canRelease, Bool.and_eq_true, Bool.not_eq_true'] at hr
        show LasProtocol.step (absState s) (LSPhase.release ⟨none, 0, 0⟩) = _
        simp only [absState, LasProtocol.step, hr.1, hr.2]
        rfl
      · rw [if_neg hr] at hstep; simp at hstep

/-- **★ WHOLE-TRACE SIMULATION**, at any trace length. -/
theorem run_simulates (M : Device) (ax : PKind) : ∀ (ops : List QECOp) (s s' : Kern),
    run M s ops = some s' →
    (toPhases ax ops).foldl LasProtocol.step (absState s) = absState s'
  | [], s, s', hrun => by rw [run] at hrun; cases hrun; rfl
  | op :: ops, s, s', hrun => by
      rw [run] at hrun
      cases hst : step M s op with
      | none => rw [hst] at hrun; simp at hrun
      | some t =>
          rw [hst] at hrun
          rw [toPhases_cons, List.foldl_append, step_simulates M ax s t op hst]
          exact run_simulates M ax ops t s' hrun

/-! ## §3. ★★ THE REFINEMENT THEOREM.

Anything the resource kernel runs to completion is protocol-conformant.  The compiler's verifier
therefore needs no re-proof: the kernel's admission implies it. -/

/-- **★★ KERNEL ACCEPTANCE IMPLIES PROTOCOL CONFORMANCE.**  The hypotheses are exactly "the run
finished cleanly": no grant leaked, no seam left open — which is what the kernel's own
`release`/`split` discipline is for. -/
theorem kernel_refines_protocol (M : Device) (ax : PKind) (ops : List QECOp) (s' : Kern)
    (hrun : run M emptyKern ops = some s')
    (hgrant : s'.grant = none) (hmerge : s'.merging = false) :
    LasProtocol.lasWellFormed (toPhases ax ops) = true := by
  unfold LasProtocol.lasWellFormed
  rw [← absState_empty, run_simulates M ax ops emptyKern s' hrun]
  simp only [absState, hgrant, hmerge, Option.isSome_none]
  rfl

/-! ## §4. ★ THE REFINEMENT IS STRICT.

If the containment were an equality the kernel would have bought nothing.  `Adversarial` attack 3's
program — a merge over NO patches — is accepted by `LasProtocol` and refused by the kernel. -/

/-- The empty-merge trace, as kernel operations. -/
def emptyMergeOps : List QECOp :=
  [.alloc pA, .alloc pB, .request corridorAB, .merge [], .extract 3, .split, .release]

/-- **★ ACCEPTED BY THE PROTOCOL, REFUSED BY THE KERNEL.**  Both halves on the SAME trace, so this
is a strict-containment witness rather than two unrelated facts. -/
theorem refinement_is_strict :
    LasProtocol.lasWellFormed (toPhases PKind.z emptyMergeOps) = true
      ∧ (run tinyBoard emptyKern emptyMergeOps).isSome = false := by
  refine ⟨by decide, by decide⟩

/-- ...and the kernel is not merely refusing everything: the SAME trace with a genuine two-patch
merge is accepted by both.  Without this the strictness above would be uninformative. -/
def goodMergeOps : List QECOp :=
  [.alloc pA, .alloc pB, .request corridorAB, .merge [0, 1], .extract 3, .split, .release]

theorem both_accept_the_real_surgery :
    LasProtocol.lasWellFormed (toPhases PKind.z goodMergeOps) = true
      ∧ (run tinyBoard emptyKern goodMergeOps).isSome = true := by
  refine ⟨by decide, by decide⟩

/-! ## §5. ★ THE RESOURCE HALF — the compiler's routing tally is REALISED.

`emittedRoutingPeak` is the number the parametric compiler reports.  Attack 1 is that the number
need not correspond to anything.  Here every width the compiler tallies is the size of a region the
kernel actually placed on the device, so the reported peak is bounded by the machine. -/

theorem routingPeak_bounded (M : Device) (ax : PKind) : ∀ (ops : List QECOp) (s s' : Kern),
    run M s ops = some s' → emittedRoutingPeak (toPhases ax ops) ≤ M.maxCells
  | [], _, _, _ => Nat.zero_le _
  | op :: ops, s, s', hrun => by
      rw [run] at hrun
      cases hst : step M s op with
      | none => rw [hst] at hrun; simp at hrun
      | some t =>
          rw [hst] at hrun
          have ih := routingPeak_bounded M ax ops t s' hrun
          cases op with
          | magic k n => exact ih
          | decode r =>
              simp only [step] at hst
              cases hst
              exact ih
          | request g =>
              simp only [step] at hst
              by_cases hq : canRequest M s g = true
              · simp only [canRequest, Bool.and_eq_true, decide_eq_true_eq] at hq
                show max g.length (emittedRoutingPeak (toPhases ax ops)) ≤ M.maxCells
                exact Nat.max_le.mpr ⟨by omega, ih⟩
              · rw [if_neg hq] at hst; simp at hst
          | alloc r => exact ih
          | free => exact ih
          | merge ps => exact ih
          | extract r => exact ih
          | split => exact ih
          | release => exact ih

/-- **★ THE REPORTED ROUTING PEAK FITS THE MACHINE**, for any accepted trace of any length. -/
theorem compiler_routing_number_is_realisable (M : Device) (ax : PKind) (ops : List QECOp)
    (s' : Kern) (hrun : run M emptyKern ops = some s') :
    emittedRoutingPeak (toPhases ax ops) ≤ M.maxCells :=
  routingPeak_bounded M ax ops emptyKern s' hrun

/-! ## §6. THE GATE. -/

#verify_clean absState_empty
#verify_clean step_simulates
#verify_clean run_simulates
#verify_clean kernel_refines_protocol
#verify_clean refinement_is_strict
#verify_clean both_accept_the_real_surgery
#verify_clean routingPeak_bounded
#verify_clean compiler_routing_number_is_realisable

end FormalRV.QEC.Kernel
