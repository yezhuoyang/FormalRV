import FormalRV.Compile.Passes.Allocation.AllocationSound
import FormalRV.Compile.Passes.Layout.LayoutCallM
import FormalRV.Compile.Passes.Layout.LayoutSoundFusedBM
import FormalRV.Compile.Passes.Layout.LayoutSoundHadM
import FormalRV.Compile.Passes.Layout.LayoutSoundPairM
import FormalRV.Compile.Passes.Ccz.CczSoundM
import FormalRV.Compile.Passes.Toffoli.ToffoliSoundM
import FormalRV.Compile.Passes.Layout.LayoutMainM

/-!
# The allocation is sound for the statement rules

The rules for loops, branches, guards, A-Toffoli, measurements, readouts, frames, rotations and
preparations allocate soundly (`allocSim_forRange`, `allocSim_ite`, `allocSim_measure`, …).
`AllocationSoundM` adds the rules for teleported `CCZ` states and surgeries, the calls and the
main theorem.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Core.Symbolic (ScalarEnv)
open FormalRV.QParam.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWordL vWordsL vLeafL vFrameL
  PLayout PFam FusedGate Trio phiF phiO phiL toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.Passes.Layout
open scoped Kronecker
open FormalRV.Compile.Passes.Conv (ce eval_ce)
open FormalRV.QParamQEC.Syntax (Formal Prog)
open FormalRV.Compile.Passes.Select
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.Compile.Passes.Desugar (desugar freshPlacements)
open FormalRV.Compile.Passes.Select (VGadget staticCtx static_visible)
open FormalRV.Compile.Passes.Allocation
open FormalRV.Core.Symbolic (NExpr)

/-! ## §2. Statements -/

/-- **A request's logical-ancilla blocks are live**: its data operands are in the data family,
and each port operand is a block the state binds. -/
theorem portTarget_live {fams : List String} {env : Env} {Γ : LState} {L : Ledger}
    (hfam : ∀ F ∈ fams, F ≠ env.logicalFamily) (hlf : env.logicalFamily = "LogicalAncilla")
    (hgood : Good env Γ L) :
    ∀ {ops : List Operand} {t : LTarget}, portTargetM fams Γ.ports ops = some t →
      TargetLive env t L
  | [], t, h => by
      simp only [portTargetM, Option.some.injEq] at h
      subst h
      intro f hf; simp [Env.target] at hf
  | .data f :: ops, t, h => by
      simp only [portTargetM] at h
      split at h
      · rename_i hf
        obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
        intro g hg hgf
        simp only [Env.target, List.map_cons, List.mem_cons] at hg
        rcases hg with rfl | hg
        · exfalso
          simp only [Env.ground] at hgf
          exact hfam _ hf hgf
        · exact portTarget_live hfam hlf hgood ht' g (by simpa [Env.target] using hg) hgf
      · cases h
  | .port e kind :: ops, t, h => by
      simp only [portTargetM] at h
      split at h
      · rename_i patch hp
        obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
        intro g hg hgf
        simp only [Env.target, List.map_cons, List.mem_cons] at hg
        rcases hg with rfl | hg
        · obtain ⟨s, hs⟩ := plookup_mem hp
          have := hgood.ports s patch hs
          simp only [Env.ground, hlf, ite_true]
          exact this
        · exact portTarget_live hfam hlf hgood ht' g (by simpa [Env.target] using hg) hgf
      · cases h

/-! ## §6. Loops and cursors -/

/-- The rules only move the physical cursor forward. -/
theorem lays_phys {fams : List String} {ck : String → Nat} {πm : ProtocolM}
    {sums : String → Option GSum}
    {C : IdxExpr} {F : List Fact} (env : Env) {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fams πm ck sums C F Γ v q Γ') : env.eval Γ.cur.phys ≤ env.eval Γ'.cur.phys := by
  induction h with
  | skip => exact le_refl _
  | seq _ _ iha ihb => exact le_trans iha ihb
  | measure | measureStore =>
      simp only [Cursors.advance, Env.eval_add]
      omega
  | readout | readoutStore => exact le_refl _
  | fused | fusedH | fusedPair =>
      simp only [LState.afterFusedM, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add]
      omega
  | ccz =>
      simp only [LState.afterCczM, cczPlanM, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | hadamard =>
      simp only [LState.afterHadM, Cursors.had₅M, Cursors.had₄M, Cursors.had₃M, Cursors.had₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add]
      omega
  | frame => exact le_refl _
  | condFrame | condFrameSrc => exact le_refl _
  | guard _ _ _ ih | guardSrc _ _ _ ih => exact ih
  | toffoli _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihb => exact le_trans iha ihb
  | iteTrue _ _ ih => exact ih
  | iteFalse _ _ ih => exact ih
  | forRange =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_phys]
      exact Nat.le_add_right _ _
  | forDown =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_phys]
      exact Nat.le_add_right _ _
  | call =>
      simp only [LState.afterCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | prepare => exact le_refl _
  | rotate =>
      simp only [LState.afterRot, Env.eval_add]
      exact Nat.le_add_right _ _
  | selfCall =>
      simp only [LState.afterSelfCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | fanArm =>
      simp only [LState.afterFanM, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁,
        Cursors.advance, Env.eval_add]
      omega
  | fan _ _ _ ih => exact ih
  | conv _ hc ih => exact le_of_le_of_eq ih (hc env).2.1

/-! ## §7. The rules allocate soundly -/

section rules

variable (fams : List String) (R : String → List String) (P : VarEnv)

/-- The statement proved for every derivation: at every parameter point agreeing with a source
context, where the facts hold and the rank ceiling is within the call budget, the allocation
walk of the emitted program succeeds from any ledger whose bands lie below the cursors, and
ends with its bands below the final cursors and its live blocks kept. -/
def AllocSim (call : ACall) (C : IdxExpr) (bound : Nat) (F : List Fact) (Γ Γ' : LState)
    (v : VProg) (q : Prog) : Prop :=
  ∀ vctx env, Agrees fams vctx env → Visible (vbelow R v) P vctx → env.globals = P →
    (∀ x ∈ vbinders v, x ∉ vbelow R v) → FactsHold env F → env.eval C ≤ bound →
    ∀ L, Good env Γ L → ∃ L', allocBody call env q L = .ok L' ∧ Good env Γ' L' ∧ Grows L L'

variable {fams R P} {π : Protocol} {ck : String → Nat} {πm : ProtocolM}
    {sums : String → Option GSum} {call : ACall} {C : IdxExpr} {bound : Nat} {F : List Fact}

theorem allocSim_forRange {Γ Γb : LState} {v : String} {lo hi : IdxExpr} {b : VProg}
    {qb : Prog} {W : Cursors} {X X' : List Entry} {blk : Nat} (hvd : v ≠ rvDatabase)
    (hlo : srcFree lo = true) (hhi : srcFree hi = true) (hvΓ : v ∉ Γ.freeVars)
    (hvlo : v ∉ lo.freeVars []) (hvhi : v ∉ hi.freeVars []) (hvW : v ∉ W.freeVars)
    (hvF : v ∉ factsFV F) (hvC : v ∉ C.freeVars [])
    (hpitch : ∀ env : Env, env.eval lo ≤ env.eval (.var v) → env.eval (.var v) < env.eval hi →
      Cursors.Within env (Γ.trip sums b (.sub (.var v) lo) W).cur Γb.cur W)
    (ih : AllocSim fams R P call C bound (.range v lo hi :: F)
      (Γ.tripX sums b (.sub (.var v) lo) W X) Γb b qb) :
    AllocSim fams R P call C bound F Γ (Γ.afterLoopX sums b (.sub hi lo) W blk X')
      (.forRange v lo hi b) (.forRange v lo hi qb) := by
  intro vctx env hA hvis hglob hbind hF hC L₀ hgood
  set elo := vctx.eval lo with helo
  have hlo' : env.eval lo = elo := hA.eval hlo
  have hhi' : env.eval hi = vctx.eval hi := hA.eval hhi
  have hlo'' : ∀ m, (env.bind v m).eval lo = elo := fun m ↦
    ((envAgreeOn_bind env hvlo m).eval (fun x hx ↦ hx)).trans hlo'
  have hhi'' : ∀ m, (env.bind v m).eval hi = vctx.eval hi := fun m ↦
    ((envAgreeOn_bind env hvhi m).eval (fun x hx ↦ hx)).trans hhi'
  have hWp : ∀ m, (env.bind v m).eval W.phys = env.eval W.phys := fun m ↦
    (envAgreeOn_bind env hvW m).eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWl : ∀ m, (env.bind v m).eval W.logical = env.eval W.logical := fun m ↦
    (envAgreeOn_bind env hvW m).eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hoff : ∀ j, (env.bind v (elo + j)).eval (.sub (.var v) lo) = j := by
    intro j
    rw [Env.eval_sub, Env.eval_bind_self, hlo'']
    omega
  rw [allocBody_forRange, hlo', hhi']
  refine alloc_trips env Γ (Γ.tripX sums b (.sub (.var v) lo) W X) Γb _
    (fun j ↦ env.bind v (elo + j)) _ (vctx.eval hi - elo) (env.eval W.phys) (env.eval W.logical)
    (fun _ ↦ rfl) (fun j ↦ ?_) (fun j ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) ?_ ?_ ?_ ?_ ?_ L₀ hgood
  · show (env.bind v (elo + j)).eval (Γ.cur.shift _ W).phys = _
    rw [shift_phys, hoff, hWp, (envAgreeOn_bind env hvΓ _).eval (fun x hx ↦ phys_mem_freeVars hx)]
  · show (env.bind v (elo + j)).eval (Γ.cur.shift _ W).logical = _
    rw [shift_logical, hoff, hWl,
      (envAgreeOn_bind env hvΓ _).eval (fun x hx ↦ logical_mem_freeVars hx)]
  · have hpit := (hpitch (env.bind v (elo + j)) (by rw [Env.eval_bind_self, hlo'']; omega)
      (by rw [Env.eval_bind_self, hhi'']; omega)).2.1
    rw [hWp] at hpit
    exact hpit
  · have hpit := (hpitch (env.bind v (elo + j)) (by rw [Env.eval_bind_self, hlo'']; omega)
      (by rw [Env.eval_bind_self, hhi'']; omega)).2.2.1
    rw [hWl] at hpit
    exact hpit
  · show env.eval (Γ.cur.shift _ W).phys = _
    rw [shift_phys, Env.eval_sub, hlo', hhi']
  · show env.eval (Γ.cur.shift _ W).logical = _
    rw [shift_logical, Env.eval_sub, hlo', hhi']
  · intro j s p hs
    rcases List.mem_append.mp hs with hs | hs
    · exact absurd hs (not_bound_barriers _ s p)
    · exact ⟨hs, (envAgreeOn_bind env hvΓ _).eval (fun x hx ↦ ports_mem_freeVars
        (List.mem_flatMap.mpr ⟨_, hs, by simp [PEntry.freeVars, hx]⟩))⟩
  · intro s p hs
    rcases List.mem_append.mp hs with hs | hs
    · exact absurd hs (not_bound_barriers _ s p)
    · exact hs
  · intro j hj L hL
    exact ih _ _ (agrees_bind_source hA hvd _)
      (visible_bind hvis (hbind v (List.mem_cons_self ..)) _) hglob
      (fun x hx ↦ hbind x (List.mem_cons_of_mem _ hx))
      (fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf
        · show _ ∧ _
          rw [Env.eval_bind_self, hlo'', hhi'']; omega
        · exact factsHold_bind hvF _ hF f hf)
      (by rw [(envAgreeOn_bind env hvC _).eval (fun x hx ↦ hx)]; exact hC) L hL

end rules

section rules2

variable {fams : List String} {R : String → List String} {P : VarEnv} {π : Protocol}
    {ck : String → Nat} {πm : ProtocolM}
  {sums : String → Option GSum} {call : ACall} {C : IdxExpr} {bound : Nat} {F : List Fact}

theorem allocSim_forDown {Γ Γb : LState} {v kv : String} {hi : IdxExpr} {b : VProg}
    {qb : Prog} {W : Cursors} {X' : List Entry} {blk : Nat} (hvd : v ≠ rvDatabase)
    (hk : reserved kv = true)
    (hhi : srcFree hi = true) (hkhi : kv ∉ hi.freeVars []) (hvhi : v ∉ hi.freeVars [])
    (hvk : v ≠ kv) (hvΓ : v ∉ Γ.freeVars) (hkΓ : kv ∉ Γ.freeVars) (hvW : v ∉ W.freeVars)
    (hkW : kv ∉ W.freeVars) (hvF : v ∉ factsFV F) (hkF : kv ∉ factsFV F)
    (hvC : v ∉ C.freeVars []) (hkC : kv ∉ C.freeVars [])
    (hpitch : ∀ env : Env, env.eval (.var kv) < env.eval hi →
      env.eval (.var v) + env.eval (.var kv) + 1 = env.eval hi →
      Cursors.Within env (Γ.trip sums b (.var kv) W).cur Γb.cur W)
    (ih : AllocSim fams R P call C bound (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F)
      (Γ.trip sums b (.var kv) W) Γb b qb) :
    AllocSim fams R P call C bound F Γ (Γ.afterLoopX sums b hi W blk X') (.forDown v hi b)
      (.forRange kv (.lit 0) hi (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
        (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb)) := by
  intro vctx env hA hvis hglob hbind hF hC L₀ hgood
  set n := vctx.eval hi with hn
  have hhi' : env.eval hi = n := hA.eval hhi
  let envj : Nat → Env := fun j ↦ (env.bind kv j).bind v (n - 1 - j)
  have hagj : ∀ j, EnvAgreeOn Γ.freeVars env (envj j) := fun j ↦
    (envAgreeOn_bind env hkΓ j).trans (envAgreeOn_bind _ hvΓ _)
  have hagWj : ∀ j, EnvAgreeOn W.freeVars env (envj j) := fun j ↦
    (envAgreeOn_bind env hkW j).trans (envAgreeOn_bind _ hvW _)
  have hhij : ∀ j, (env.bind kv j).eval hi = n := fun j ↦
    ((envAgreeOn_bind env hkhi j).eval (fun x hx ↦ hx)).trans hhi'
  have hhijj : ∀ j, (envj j).eval hi = n := fun j ↦
    ((envAgreeOn_bind (env.bind kv j) hvhi _).eval (fun x hx ↦ hx)).trans (hhij j)
  have hkv : ∀ j, (envj j).eval (.var kv) = j := by
    intro j
    have hne : v ≠ kv := hvk
    show ScalarEnv.get ((envj j).vars ++ (envj j).globals) kv = j
    simp only [envj]
    rw [Env.bind_scope, Core.Symbolic.ScalarEnv.get_cons, ite_eq_right hne]
    exact Env.eval_bind_self env kv j
  have hWp : ∀ j, (envj j).eval W.phys = env.eval W.phys := fun j ↦
    (hagWj j).eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWl : ∀ j, (envj j).eval W.logical = env.eval W.logical := fun j ↦
    (hagWj j).eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hone : ∀ (e : Env) (x : IdxExpr), e.eval (.add x (.lit 1)) - e.eval x = 1 := by
    intro e x
    rw [Env.eval_add, Env.eval_lit]
    omega
  have hinner : ∀ j L, allocBody call (env.bind kv (0 + j))
      (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
        (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb) L =
        allocBody call (envj j) qb L := by
    intro j L
    rw [allocBody_forRange, hone, show List.range 1 = [0] from rfl, allocTrips_singleton]
    simp only [envj, Env.eval_sub, Env.eval_lit, Nat.zero_add, Nat.add_zero, hhij,
      Env.eval_bind_self]
  rw [allocBody_forRange, hhi', Env.eval_lit, Nat.sub_zero]
  refine alloc_trips env Γ (Γ.trip sums b (.var kv) W) Γb _ envj _ n (env.eval W.phys)
    (env.eval W.logical) (fun _ ↦ rfl) (fun j ↦ ?_) (fun j ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    ?_ ?_ ?_ ?_ ?_ L₀ hgood
  · show (envj j).eval (Γ.cur.shift _ W).phys = _
    rw [shift_phys, hkv, hWp, (hagj j).eval (fun x hx ↦ phys_mem_freeVars hx)]
  · show (envj j).eval (Γ.cur.shift _ W).logical = _
    rw [shift_logical, hkv, hWl, (hagj j).eval (fun x hx ↦ logical_mem_freeVars hx)]
  · have hvj : (envj j).eval (.var v) = n - 1 - j := Env.eval_bind_self _ v _
    have hpit := (hpitch (envj j) (by rw [hkv, hhijj]; exact hj)
      (by rw [hkv, hhijj, hvj]; omega)).2.1
    rw [hWp] at hpit
    exact hpit
  · have hvj : (envj j).eval (.var v) = n - 1 - j := Env.eval_bind_self _ v _
    have hpit := (hpitch (envj j) (by rw [hkv, hhijj]; exact hj)
      (by rw [hkv, hhijj, hvj]; omega)).2.2.1
    rw [hWl] at hpit
    exact hpit
  · show env.eval (Γ.cur.shift _ W).phys = _
    rw [shift_phys, hhi']
  · show env.eval (Γ.cur.shift _ W).logical = _
    rw [shift_logical, hhi']
  · intro j s p hs
    rcases List.mem_append.mp hs with hs | hs
    · exact absurd hs (not_bound_barriers _ s p)
    · exact ⟨hs, (hagj j).eval (fun x hx ↦ ports_mem_freeVars
        (List.mem_flatMap.mpr ⟨_, hs, by simp [PEntry.freeVars, hx]⟩))⟩
  · intro s p hs
    rcases List.mem_append.mp hs with hs | hs
    · exact absurd hs (not_bound_barriers _ s p)
    · exact hs
  · intro j hj L hL
    have hvj : (envj j).eval (.var v) = n - 1 - j := Env.eval_bind_self _ v _
    obtain ⟨L', h1, h2, h3⟩ := ih _ (envj j)
      (agrees_bind_source (agrees_bind_reserved hA hk j) hvd _)
      (visible_bind hvis (hbind v (List.mem_cons_self ..)) _) hglob
      (fun x hx ↦ hbind x (List.mem_cons_of_mem _ hx))
      (fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf
        · show _ ∧ _
          rw [hkv, hhijj, Env.eval_lit]; omega
        rcases List.mem_cons.mp hf with rfl | hf
        · show _ ∧ _
          rw [hvj, hhijj, Env.eval_lit]; omega
        · exact factsHold_bind hvF _ (factsHold_bind hkF j hF) f hf)
      (by
        rw [(envAgreeOn_bind (env.bind kv j) hvC _).eval (fun x hx ↦ hx),
          (envAgreeOn_bind env hkC j).eval (fun x hx ↦ hx)]
        exact hC) L hL
    exact ⟨L', (hinner j L).trans h1, h2, h3⟩

end rules2

section rules3

variable {fams : List String} {R : String → List String} {P : VarEnv} {π : Protocol}
    {ck : String → Nat} {πm : ProtocolM}
  {sums : String → Option GSum} {call : ACall} {C : IdxExpr} {bound : Nat} {F : List Fact}

theorem allocSim_ite {Γ Γ₁ Γ₂ : LState} {p : GPred} {a b : VProg} {qa qb : Prog}
    {g : IdxExpr} {gv ev : String}
    (hg : ∀ (σ : VarEnv) (aenv : ArrEnv), g.eval σ aenv = if p.eval σ aenv then 1 else 0)
    (hgfree : srcFree g = true) (hgv : reserved gv = true) (hev : reserved ev = true)
    (hgvΓ : gv ∉ Γ.freeVars)
    (hevΓ : ev ∉ (⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ : LState).freeVars)
    (hgvF : gv ∉ factsFV F) (hevF : ev ∉ factsFV F)
    (hgvC : gv ∉ C.freeVars []) (hevC : ev ∉ C.freeVars [])
    (ha : Lays fams πm ck sums C (.nz g :: F) Γ a qa Γ₁)
    (hb : Lays fams πm ck sums C (.nz (.sub (.lit 1) g) :: F)
    ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ b qb Γ₂)
    (hgv₁ : gv ∉ Γ₁.cur.freeVars) (hev₂ : ev ∉ Γ₂.cur.freeVars)
    (iha : AllocSim fams R P call C bound (.nz g :: F) Γ Γ₁ a qa)
    (ihb : AllocSim fams R P call C bound (.nz (.sub (.lit 1) g) :: F)
      ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ Γ₂ b qb) :
    AllocSim fams R P call C bound F Γ
      { Γ₂ with recs := (written sums a ++ written sums b).map .barrier ++ Γ.recs
                ports := (pmasks sums a ++ pmasks sums b) ++ Γ.ports }
      (.ite p a b)
      (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb)) := by
  intro vctx env hA hvis hglob hbind hF hC L₀ hgood
  have hgeval : env.eval g = if p.eval vctx.scope vctx.aenv then 1 else 0 := by
    rw [hA.eval hgfree]; exact hg _ _
  have hcurP : ∀ (x : String) (m : Nat) (c : Cursors), x ∉ c.freeVars →
      (env.bind x m).eval c.phys = env.eval c.phys := fun x m c hx ↦
    (envAgreeOn_bind env hx m).eval (fun y hy ↦ by simp [Cursors.freeVars, hy])
  have hcurL : ∀ (x : String) (m : Nat) (c : Cursors), x ∉ c.freeVars →
      (env.bind x m).eval c.logical = env.eval c.logical := fun x m c hx ↦
    (envAgreeOn_bind env hx m).eval (fun y hy ↦ by simp [Cursors.freeVars, hy])
  have hfinal : ∀ s q, PEntry.bound s q ∈ (pmasks sums a ++ pmasks sums b) ++ Γ.ports →
      PEntry.bound s q ∈ Γ.ports ∧
        env.frame.logical + env.eval q = env.frame.logical + env.eval q := by
    intro s q hs
    rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact (show False from pmasks_inert _ a _ hs).elim
      · exact (show False from pmasks_inert _ b _ hs).elim
    · exact ⟨hs, rfl⟩
  by_cases hp : p.eval vctx.scope vctx.aenv = true
  · rw [hp, ite_eq_left rfl] at hgeval
    have hgb : (env.bind gv 0).eval g = env.eval g :=
      (envAgreeOn_bind env (not_mem_of_srcFree hgfree hgv) 0).eval (fun x hx ↦ hx)
    have hCb : (env.bind gv 0).eval C = env.eval C :=
      (envAgreeOn_bind env hgvC 0).eval (fun x hx ↦ hx)
    obtain ⟨L₁, h1, hg1, hr1⟩ := iha vctx (env.bind gv 0) (agrees_bind_reserved hA hgv 0)
      (hvis.mono fun x hx ↦ vbelow_ite_left hx)
      hglob (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_ite_left hx'))
      (fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf
        · show (env.bind gv 0).eval g ≠ 0
          rw [hgb, hgeval]; exact one_ne_zero
        · exact factsHold_bind hgvF 0 hF f hf)
      (by rw [hCb]; exact hC) L₀ (hgood.congr (envAgreeOn_bind env hgvΓ 0))
    refine ⟨L₁, allocBody_seq (L₁ := L₁) ?_ ?_, hg1.moveTo hgood hr1 ?_ ?_ hfinal, hr1⟩
    · rw [allocBody_forRange, hgeval, Env.eval_lit, show List.range (1 - 0) = [0] from rfl,
        allocTrips_singleton]
      exact h1
    · simp only [allocBody_forRange, Env.eval_sub, Env.eval_lit, hgeval]
      rfl
    · simp only [Env.physAt]
      rw [hcurP gv 0 Γ₁.cur hgv₁]
      exact Nat.add_le_add_left (lays_phys env hb) _
    · rw [hcurL gv 0 Γ₁.cur hgv₁]
      exact Nat.add_le_add_left (lays_logical env hb) _
  · rw [ite_eq_right hp] at hgeval
    have hgb : (env.bind ev 0).eval g = env.eval g :=
      (envAgreeOn_bind env (not_mem_of_srcFree hgfree hev) 0).eval (fun x hx ↦ hx)
    have hCb : (env.bind ev 0).eval C = env.eval C :=
      (envAgreeOn_bind env hevC 0).eval (fun x hx ↦ hx)
    have hstart : Good env ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ L₀ :=
      hgood.moveTo hgood (Grows.refl _)
        (Nat.add_le_add_left (lays_phys env ha) _)
        (Nat.add_le_add_left (lays_logical env ha) _) (fun s q hs ↦ ⟨hs, rfl⟩)
    obtain ⟨L₂, h2, hg2, hr2⟩ := ihb vctx (env.bind ev 0) (agrees_bind_reserved hA hev 0)
      (hvis.mono fun x hx ↦ vbelow_ite_right hx)
      hglob (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_ite_right hx'))
      (fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf
        · show (env.bind ev 0).eval (.sub (.lit 1) g) ≠ 0
          rw [Env.eval_sub, Env.eval_lit, hgb, hgeval]; exact one_ne_zero
        · exact factsHold_bind hevF 0 hF f hf)
      (by rw [hCb]; exact hC) L₀ (hstart.congr (envAgreeOn_bind env hevΓ 0))
    refine ⟨L₂, allocBody_seq (L₁ := L₀) ?_ ?_, hg2.moveTo hgood hr2 ?_ ?_ hfinal, hr2⟩
    · simp only [allocBody_forRange, Env.eval_lit, hgeval]
      rfl
    · rw [allocBody_forRange, Env.eval_sub, Env.eval_lit, Env.eval_lit, hgeval,
        show List.range (1 - 0 - 0) = [0] from rfl, allocTrips_singleton]
      exact h2
    · simp only [Env.physAt]
      rw [hcurP ev 0 Γ₂.cur hev₂]
      exact le_refl _
    · rw [hcurL ev 0 Γ₂.cur hev₂]
      exact le_refl _

theorem allocSim_guard {Γ Γ₁ : LState} {s : CSite} {b : VProg} {q : Prog} {sels : List CSel}
    (ih : AllocSim fams R P call C bound F Γ Γ₁ b q) :
    AllocSim fams R P call C bound F Γ
      { Γ₁ with recs := (written sums b).map .barrier ++ Γ.recs
                ports := pmasks sums b ++ Γ.ports } (.guard s b) (.guard sels q) := by
  intro vctx env hA hvis hglob hbind hF hC L₀ hgood
  obtain ⟨L₁, h1, hg1, _⟩ := ih vctx env hA hvis hglob hbind hF hC L₀ hgood
  refine ⟨{ L₁ with physLive := L₀.physLive, logLive := L₀.logLive }, by simp only [allocBody, h1],
    ⟨hg1.phys, hg1.log, fun s2 q hs ↦ ?_⟩, fun j hj ↦ hj⟩
  rcases List.mem_append.mp hs with hs | hs
  · exact (show False from pmasks_inert _ b _ hs).elim
  · exact hgood.ports s2 q hs


/-- A-Toffoli allocates as its program does: its port masks name no block. -/
theorem allocSim_toff {Γ Γ₁ : LState} {a b t : FormalRV.QParamQEC.Syntax.LFactor}
    {pre : Option FormalRV.Compile.Passes.Select.Quart} {x₁ : FormalRV.Compile.Passes.Select.Quart}
    {us : List FormalRV.Compile.Passes.Select.TUnit}
    {ns : List FormalRV.Compile.Passes.Select.Quart}
    {x₂ : FormalRV.Compile.Passes.Select.Quart} {post : Option FormalRV.Compile.Passes.Select.Quart}
    {q : Prog} {rd : FormalRV.PPM.Prog.PKind → Bool} (hports : ∃ ppre, Γ₁.ports = ppre ++ Γ.ports ∧
      ∀ env, PMaskedBy env ppre
      (pmasks sums (FormalRV.Compile.Passes.Readout.toffVR rd a b t pre x₁ us ns x₂ post)))
    (ih : AllocSim fams R P call C bound F Γ Γ₁
      (FormalRV.Compile.Passes.Readout.toffVR rd a b t pre x₁ us ns x₂ post) q) :
    AllocSim fams R P call C bound F Γ
      { Γ₁ with recs := (FormalRV.Compile.Passes.Select.toffRecords pre x₁ us ns x₂ post).map .barrier ++ Γ.recs
                ports := (FormalRV.Compile.Passes.Select.toffPorts pre x₁ us ns x₂ post).map .mask ++
                  Γ.ports }
      (.leaf (.toffoli a b t pre x₁ us ns x₂ post)) q := by
  intro vctx env hA _ hglob _ hF hC L₀ hgood
  obtain ⟨ppre, hppre, -⟩ := hports
  obtain ⟨L₁, h1, hg1, hgr⟩ := ih vctx env hA
    (fun x hx ↦ by
      simp [FormalRV.Compile.Passes.Select.vbelow, FormalRV.Compile.Passes.Readout.toffVR,
        vcalls_leavesV] at hx) hglob
    (fun x hx ↦ by simp [FormalRV.Compile.Passes.Readout.toffVR, vbinders_leavesV] at hx) hF hC L₀
    hgood
  refine ⟨L₁, h1, ⟨hg1.phys, hg1.log, fun s2 q₂ hs ↦ ?_⟩, hgr⟩
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨a₀, -, h⟩ := List.mem_map.mp hs
    cases h
  · exact hg1.ports s2 q₂ (by rw [hppre]; exact List.mem_append_right _ hs)

theorem allocSim_measure {Γ : LState} {ops : List Operand} {dst : CSite} {target : LTarget}
    (wd reserve : IdxExpr) (htarget : portTargetM fams Γ.ports ops = some target)
    (hreserve : ∀ env : Env, env.eval wd ≤ env.eval reserve) :
    AllocSim fams R P call C bound F Γ
      { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
        ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror } (.leaf (.measure ops dst))
      (surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
        (Γ.cur.syndrome wd) (Γ.cur.parent π wd)) :=
  fun _ env hA _ _ _ _ _ L hgood ↦ alloc_surgery call env Γ L π target wd reserve dst
    (hreserve env) hgood (portTarget_live hA.family hA.lfam hgood htarget)

/-- The store after a measurement allocates nothing and names no qubit. -/
theorem allocSim_measureStore {Γ : LState} {ops : List Operand} {dst : CSite} {target : LTarget}
    (wd reserve : IdxExpr) (htarget : portTargetM fams Γ.ports ops = some target)
    (hreserve : ∀ env : Env, env.eval wd ≤ env.eval reserve) :
    AllocSim fams R P call C bound F Γ
      { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
        ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror } (.leaf (.measure ops dst))
      (.seq (surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
          (Γ.cur.syndrome wd) (Γ.cur.parent π wd))
        (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.selector π) 0)))) := by
  have hm : AllocSim fams R P call C bound F Γ
      { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
        ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror } (.leaf (.measure ops dst))
      (surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
        (Γ.cur.syndrome wd) (Γ.cur.parent π wd)) := allocSim_measure wd reserve htarget hreserve
  intro vctx env hA hvis hglob hbind hF hC L hgood
  obtain ⟨L', h1, hg, hgr⟩ := hm vctx env hA hvis hglob hbind hF hC L hgood
  exact ⟨L', allocBody_seq h1 rfl, hg, hgr⟩

/-- The readout allocates nothing: it names the port's block, which is live, and hides the
port. -/
theorem allocSim_readout {Γ : LState} {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite}
    {f : LFactor} {w : Nat} (htarget : portTargetM fams Γ.ports [.port e kind] = some [f]) :
    AllocSim fams R P call C bound F Γ (Γ.afterReadout dst e w) (.leaf (.readout e kind dst))
      (readoutBlock f (Γ.cur.readoutBand w)) := by
  intro _ env hA _ _ _ _ _ L hgood
  refine ⟨L, allocBody_seq (useTarget_ok (portTarget_live hA.family hA.lfam hgood htarget)) rfl,
    ⟨hgood.phys, hgood.log, fun s p hs ↦ ?_⟩, Grows.refl L⟩
  simp only [LState.afterReadout, List.mem_cons] at hs
  rcases hs with h | h
  · cases h
  · exact hgood.ports s p h

theorem allocSim_readoutStore {Γ : LState} {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind}
    {dst : CSite} {f : LFactor} {w : Nat}
    (htarget : portTargetM fams Γ.ports [.port e kind] = some [f]) :
    AllocSim fams R P call C bound F Γ (Γ.afterReadout dst e w) (.leaf (.readout e kind dst))
      (.seq (readoutBlock f (Γ.cur.readoutBand w))
        (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.readoutBand w) 0)))) := by
  intro vctx env hA hvis hglob hbind hF hC L hgood
  obtain ⟨L', h1, hg, hgr⟩ := allocSim_readout (dst := dst) (w := w) (call := call) (C := C)
    (bound := bound) (F := F) (R := R) (P := P) htarget vctx env hA hvis hglob hbind hF hC L hgood
  exact ⟨L', allocBody_seq h1 rfl, hg, hgr⟩

theorem allocSim_frame {Γ : LState} {ops : List Operand} {target : LTarget}
    (htarget : portTargetM fams Γ.ports ops = some target) :
    AllocSim fams R P call C bound F Γ Γ (.leaf (.frame ops)) (.stmt (.frame target)) :=
  fun _ _ hA _ _ _ _ _ L hgood ↦
    ⟨L, useTarget_ok (portTarget_live hA.family hA.lfam hgood htarget), hgood, Grows.refl L⟩

theorem allocSim_condFrame {Γ : LState} {s : CSite} {ops : List Operand} {target : LTarget}
    {sels : List CSel} (htarget : portTargetM fams Γ.ports ops = some target) :
    AllocSim fams R P call C bound F Γ Γ (.leaf (.condFrame s ops))
      (.stmt (.condFrame sels target)) :=
  fun _ _ hA _ _ _ _ _ L hgood ↦
    ⟨L, useTarget_ok (portTarget_live hA.family hA.lfam hgood htarget), hgood, Grows.refl L⟩

theorem allocSim_rotate {Γ : LState} {ng : Bool} {ops : List Operand}
    {exp magic al ah cl ch : IdxExpr} {target : LTarget}
    (htarget : portTargetM fams Γ.ports ops = some target) :
    AllocSim fams R P call C bound F Γ (Γ.afterRot ah ch)
    (.leaf (.rotate ng ops exp magic al ah cl ch))
      (.stmt (.ppmRot (Γ.cur.rotSpec π ng target exp magic al ah cl ch))) := by
  intro _ env hA _ _ _ _ _ L hgood
  have hbelow : ∀ j ∈ L.phys, j.empty = true ∨ j.2 ≤ env.physAt Γ.cur.phys := hgood.phys
  have hfresh : ∀ j ∈ L.phys, j.empty = true ∨
      j.2 ≤ (physIv env ⟨.add Γ.cur.phys al, .add Γ.cur.phys ah⟩).1 := fun j hj ↦
    (hbelow j hj).imp id (fun h ↦ by
      simp only [physIv, Env.physAt, Env.eval_add] at h ⊢; omega)
  have hr : (Γ.cur.rotSpec π ng target exp magic al ah cl ch).ranc =
      ⟨.add Γ.cur.phys al, .add Γ.cur.phys ah⟩ := rfl
  refine ⟨{ L with phys := physIv env ⟨.add Γ.cur.phys al, .add Γ.cur.phys ah⟩ :: L.phys
                   physLive := physIv env ⟨.add Γ.cur.phys al, .add Γ.cur.phys ah⟩ :: L.physLive },
    ?_, ⟨fun i hi ↦ ?_, hgood.log, hgood.ports⟩, fun j hj ↦ hj⟩
  · show (useTarget _ env target L >>= fun L ↦ allocPhys _ _ L) = _
    rw [useTarget_ok (portTarget_live hA.family hA.lfam hgood htarget), ok_bind, hr,
      allocPhys_ok hfresh]
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (le_refl _)
    · exact (hbelow i hi).imp id (fun h ↦ by
        simp only [LState.afterRot, Env.physAt, Env.eval_add] at h ⊢; omega)

theorem allocSim_prepare {Γ : LState} {sp : FormalRV.QParamPPM.MagicSpecies} {slot : IdxExpr} :
    AllocSim fams R P call C bound F Γ (Γ.afterPrep sp slot) (.leaf (.prepare sp slot))
      (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
      (.stmt (prepStmt sp (Γ.cur.prepBand sp)))) := by
  intro _ env _ _ _ _ _ _ L hgood
  set l := env.frame.logical + env.eval Γ.cur.logical with hl
  set ar := FormalRV.Compile.PreparationExecution.arity sp with har
  have hiv : logIv env (Γ.cur.prepBand sp) = (l, l + ar) := by
    simp only [logIv, Cursors.prepBand, Env.eval_add, Env.eval_lit, hl, har, Nat.add_assoc]
  let L1 : Ledger := { L with log := (l, l + ar) :: L.log, logLive := (l, l + ar) :: L.logLive }
  have hlive : ∃ j ∈ L1.logLive, Iv.inside (l, l + ar) j = true :=
    ⟨(l, l + ar), List.mem_cons_self .., Iv.inside_self _⟩
  have e1 : allocBody call env (.stmt (.alloc .logical (Γ.cur.prepBand sp))) L = .ok L1 := by
    show allocLog _ (logIv env (Γ.cur.prepBand sp)) L = _
    rw [hiv]
    exact allocLog_ok hgood.log
  have e2 : allocBody call env (.stmt (prepStmt sp (Γ.cur.prepBand sp))) L1 = .ok L1 := by
    cases sp <;>
    · show useLog _ (logIv env (Γ.cur.prepBand _)) L1 = _
      rw [hiv]
      exact useLog_ok hlive
  have hg : Grows L L1 := fun j hj ↦ List.mem_cons_of_mem _ hj
  refine ⟨L1, allocBody_seq e1 e2, ⟨hgood.phys, fun i hi ↦ ?_, fun s q hs ↦ ?_⟩, hg⟩
  · have hle : l + ar ≤ env.frame.logical + env.eval (Γ.afterPrep sp slot).cur.logical := by
      simp only [LState.afterPrep, Env.eval_add, Env.eval_lit, hl, har]
      omega
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr hle
    · exact (hgood.log i hi).imp id (fun h ↦ by omega)
  · rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp hs
      simp only [PEntry.bound.injEq] at he
      obtain ⟨_, rfl⟩ := he
      have hi2 : i < ar := List.mem_range.mp hi
      refine ⟨(l, l + ar), List.mem_cons_self .., ?_⟩
      simp only [Iv.inside, Env.eval_add, Env.eval_lit, hl, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      right
      omega
    · exact (hgood.ports s q hs).mono hg

end rules3

end FormalRV.Compile.Passes.LayoutM
