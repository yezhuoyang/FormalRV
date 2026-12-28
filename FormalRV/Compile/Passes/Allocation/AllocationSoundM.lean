import FormalRV.Compile.Passes.Allocation.AllocationSound
import FormalRV.Compile.Passes.Layout.LayoutCallM
import FormalRV.Compile.Passes.Layout.LayoutSoundFusedBM
import FormalRV.Compile.Passes.Layout.LayoutSoundHadM
import FormalRV.Compile.Passes.Layout.LayoutSoundPairM
import FormalRV.Compile.Passes.Ccz.CczSoundM
import FormalRV.Compile.Passes.Toffoli.ToffoliSoundM
import FormalRV.Compile.Passes.Layout.LayoutMainM

/-!
# The layout rules over a family table allocate soundly

The multi-family form of `FormalRV/Compile/Passes/Allocation/AllocationSound.lean`: the same lemmas
over a family table.

`Allocation` states what the allocations of a printed program must satisfy.  This module proves that
every program the layout rules `LayoutM.Lays fams πm ck` produce passes that walk, at every
parameter point: the rules place every band at the cursors and move the cursors past it, so the
ledger's bands all lie below the cursors (`Good`).  The fused templates, the teleported CCZ and the
Toffoli use one protocol per surgery (`πm.at target`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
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
open FormalRV.Symbolic (NExpr)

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
    rw [Env.bind_scope, Symbolic.ScalarEnv.get_cons, ite_eq_right hne]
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

/-! ### Blocks between earlier bands

R1 prints a teleported `CCZ`'s fix-ups in the reverse of the order it lays them out, so a fix-up's
walk finds bands above its own region as well as below it.  The walks below only need every earlier
band to lie outside the region they allocate in. -/

/-- **A fused block between earlier bands**: its ancilla block and its physical region are free
of earlier bands; it allocates the block and bands inside the region. -/
theorem alloc_fused'M (call : ACall) (env : Env) (hlfam : env.logicalFamily = "LogicalAncilla")
    (cur : Cursors) (blk : Nat) (π₁ π₂ : Protocol) (c : LFactor) (ts : LTarget)
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (w : Nat) (L : Ledger)
    (hdata : ∀ f ∈ c :: ts, ¬ (env.ground f).1 = env.logicalFamily)
    (hreserve₁ : env.eval width₁ ≤ env.eval reserve₁)
    (hreserve₂ : env.eval width₂ ≤ env.eval reserve₂)
    (hlog : ∀ j ∈ L.log, j.empty = true ∨ j.2 ≤ env.frame.logical + env.eval cur.logical ∨
      env.frame.logical + env.eval cur.logical + 1 ≤ j.1)
    (hphys : ∀ j ∈ L.phys, j.empty = true ∨ j.2 ≤ env.physAt cur.phys ∨
      env.physAt (cur.fused₄M π₁ π₂ reserve₁ reserve₂ w).phys ≤ j.1) :
    ∃ L', allocBody call env (fusedBlockM π₁ π₂ c ts cur blk width₁ reserve₁ width₂ reserve₂ w) L =
        .ok L' ∧
      L'.log = (env.frame.logical + env.eval cur.logical,
        env.frame.logical + env.eval cur.logical + 1) :: L.log ∧
      L'.logLive = (env.frame.logical + env.eval cur.logical,
        env.frame.logical + env.eval cur.logical + 1) :: L.logLive ∧
      ∀ j ∈ L'.phys, j ∈ L.phys ∨
        (env.physAt cur.phys ≤ j.1 ∧ j.2 ≤
        env.physAt (cur.fused₄M π₁ π₂ reserve₁ reserve₂ w).phys) := by
  set l := env.frame.logical + env.eval cur.logical with hl
  have hiv : logIv env ⟨cur.logical, .add cur.logical (.lit 1)⟩ = (l, l + 1) := by
    simp only [logIv, Env.eval_add, Env.eval_lit, hl, Nat.add_assoc]
  let L0 : Ledger := { L with log := (l, l + 1) :: L.log, logLive := (l, l + 1) :: L.logLive }
  have hlive : Live L0 l := ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  have e1 : allocBody call env
      (.stmt (.alloc .logical ⟨cur.logical, .add cur.logical (.lit 1)⟩)) L = .ok L0 := by
    show allocLog _ (logIv env _) L = _
    rw [hiv]
    exact allocLog_ok' hlog
  have e2 : allocBody call env
      (.stmt (.prepState .plus ⟨cur.logical, .add cur.logical (.lit 1)⟩)) L0 = .ok L0 := by
    show useLog _ (logIv env _) L0 = _
    rw [hiv]
    exact useLog_ok ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  have hancl : ∀ kind, (env.ground (ancillaFactor cur.logical kind)).2.1 = l := by
    intro kind
    simp [Env.ground, ancillaFactor, hlfam, hl, Env.eval_lit]
  have ht₁ : TargetLive env [c, ancillaFactor cur.logical .z] L0 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl
    · exact absurd hfam (hdata c (List.mem_cons_self ..))
    · rw [hancl]; exact hlive
  have hp₁ : env.physAt cur.fused₁.phys = env.physAt cur.phys := rfl
  have hp₂ : env.physAt (cur.fused₁.advance π₁ reserve₁).phys ≤
      env.physAt (cur.fused₄M π₁ π₂ reserve₁ reserve₂ w).phys := by
    simp only [Env.physAt, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  obtain ⟨L1, e3, hl1, hll1, hph1⟩ := alloc_surgery' call env cur.fused₁ blk L0 π₁
    [c, ancillaFactor cur.logical .z] width₁ reserve₁ hreserve₁
    (fun j hj ↦ (hphys j hj).imp id (Or.imp (fun h ↦ by rw [hp₁]; exact h)
      (fun h ↦ le_trans hp₂ h))) ht₁
  have hp₃ : env.physAt ((cur.fused₂ π₁ reserve₁).advance π₂ reserve₂).phys =
      env.physAt (cur.fused₄M π₁ π₂ reserve₁ reserve₂ w).phys := rfl
  have ht₂ : TargetLive env (ancillaFactor cur.logical .x :: ts) L1 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | ⟨f', hf', rfl⟩
    · rw [hancl]
      obtain ⟨j, hj, hin⟩ := hlive
      exact ⟨j, by rw [hll1]; exact hj, hin⟩
    · exact absurd hfam (hdata f' (List.mem_cons_of_mem _ hf'))
  obtain ⟨L2, e4, hl2, hll2, hph2⟩ :=
    alloc_surgery' call env (cur.fused₂ π₁ reserve₁) (blk + 1) L1 π₂
    (ancillaFactor cur.logical .x :: ts) width₂ reserve₂ hreserve₂
    (fun j hj ↦ by
      rcases hph1 j hj with h | ⟨_, h⟩
      · exact (hphys j h).imp id (Or.imp (fun h' ↦ by
          simp only [Env.physAt, Cursors.fused₂, Cursors.fused₁, Cursors.advance,
            Env.eval_add, Env.eval_lit] at h' ⊢; omega) (fun h' ↦ by rw [hp₃]; exact h'))
      · exact Or.inr (Or.inl h)) ht₂
  have hliveL2 : Live L2 l := by
    obtain ⟨j, hj, hin⟩ := hlive
    exact ⟨j, by rw [hll2, hll1]; exact hj, hin⟩
  have e5 : ∀ band : Band,
      allocBody call env (readoutBlock (ancillaFactor cur.logical .z) band) L2 = .ok L2 := by
    intro band
    refine allocBody_seq (useTarget_ok fun f hf _ ↦ ?_) rfl
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    subst hf
    rw [hancl]
    exact hliveL2
  have e6 : ∀ (sels : List CSel) (fs : LTarget), (∀ f ∈ fs, f ∈ c :: ts) →
      allocBody call env (.stmt (.condFrame sels fs)) L2 = .ok L2 := by
    intro sels fs hfs
    refine useTarget_ok fun f' hf' hfam ↦ ?_
    simp only [Env.target, List.mem_map] at hf'
    obtain ⟨f, hf, rfl⟩ := hf'
    exact absurd hfam (hdata f (hfs f hf))
  refine ⟨L2, ?_, by rw [hl2, hl1], by rw [hll2, hll1], fun j hj ↦ ?_⟩
  · exact allocBody_seq (allocBody_seq (allocBody_seq (allocBody_seq e1 e2)
      (allocBody_seq e3 e4)) (e5 _))
      (allocBody_seq (allocBody_seq (e6 _ [c] (fun f hf ↦ by
        rw [List.mem_singleton.mp hf]; exact List.mem_cons_self ..))
        (e6 _ ts (fun f hf ↦ List.mem_cons_of_mem _ hf)))
        (e6 _ ts (fun f hf ↦ List.mem_cons_of_mem _ hf)))
  · rcases hph2 j hj with h | ⟨h1, h2⟩
    · rcases hph1 j h with h' | ⟨h1', h2'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨by rw [← hp₁]; exact h1', le_trans h2' hp₂⟩
    · refine Or.inr ⟨?_, by rw [← hp₃]; exact h2⟩
      simp only [Env.physAt, Cursors.fused₂, Cursors.fused₁, Cursors.advance, Env.eval_add,
        Env.eval_lit] at h1 ⊢
      omega

/-- **A-Ccz allocates soundly**: the three blocks of the `CCZ` state are fresh at the logical
cursor and delivered after they are allocated; the surgeries allocate as surgeries do; the
readouts name the live blocks and the frames data blocks only; each fix-up allocates its block
and bands between the bands of the fix-ups printed before it, and leaves scope after its guard. -/
theorem allocSim_ccz {Γ : LState} {v : VProg} {a b c : LFactor} {ports : List IdxExpr}
    {recs : List CSite} {wx wz : Nat} (πof : LTarget → Protocol) (wd : LTarget → IdxExpr × IdxExpr)
    (ha : a.lfam ∈ fams) (hb : b.lfam ∈ fams) (hc : c.lfam ∈ fams)
    (hres : ∀ (t : LTarget) (env : Env), env.eval (wd t).1 ≤ env.eval (wd t).2) :
    AllocSim fams R P call C bound F Γ (Γ.afterCczM πof wd a b c wx wz ports recs) v
      (cczPlanM πof wd a b c Γ.cur Γ.blk wx wz).1 := by
  intro _ env hA _ _ _ _ _ L hgood
  set l := env.frame.logical + env.eval Γ.cur.logical with hl
  set band : Band := ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 3)⟩ with hband
  set ta : LTarget := [a, ancillaFactor (.add Γ.cur.logical (.lit 0)) .z] with hta
  set tb : LTarget := [b, ancillaFactor (.add Γ.cur.logical (.lit 1)) .z] with htb
  set tc : LTarget := [c, ancillaFactor (.add Γ.cur.logical (.lit 2)) .z] with htc
  set c₁ : Cursors := { Γ.cur with logical := .add Γ.cur.logical (.lit 3) } with hc₁
  set c₂ := c₁.advance (πof ta) (wd ta).2 with hc₂
  set c₃ := c₂.advance (πof tb) (wd tb).2 with hc₃
  set c₄ := c₃.advance (πof tc) (wd tc).2 with hc₄
  set c₅ : Cursors := { c₄ with records := .add c₄.records (.lit wx) } with hc₅
  set c₆ : Cursors := { c₅ with records := .add c₅.records (.lit wx) } with hc₆
  set c₇ : Cursors := { c₆ with records := .add c₆.records (.lit wx) } with hc₇
  set c₈ := c₇.fused₄M (πof [a, ancillaFactor c₇.logical .z]) (πof [ancillaFactor c₇.logical .x, b])
    (wd [a, ancillaFactor c₇.logical .z]).2 (wd [ancillaFactor c₇.logical .x, b]).2 wz with hc₈
  set c₉ := c₈.fused₄M (πof [a, ancillaFactor c₈.logical .z]) (πof [ancillaFactor c₈.logical .x, c])
    (wd [a, ancillaFactor c₈.logical .z]).2 (wd [ancillaFactor c₈.logical .x, c]).2 wz with hc₉
  set cF := c₉.fused₄M (πof [b, ancillaFactor c₉.logical .z]) (πof [ancillaFactor c₉.logical .x, c])
    (wd [b, ancillaFactor c₉.logical .z]).2 (wd [ancillaFactor c₉.logical .x, c]).2 wz with hcF
  set fbbc := fusedBlockM (πof [b, ancillaFactor c₉.logical .z])
    (πof [ancillaFactor c₉.logical .x, c]) b [c] c₉ (Γ.blk + 7)
    (wd [b, ancillaFactor c₉.logical .z]).1
    (wd [b, ancillaFactor c₉.logical .z]).2 (wd [ancillaFactor c₉.logical .x, c]).1
    (wd [ancillaFactor c₉.logical .x, c]).2 wz with hfbbc
  set fbac := fusedBlockM (πof [a, ancillaFactor c₈.logical .z])
    (πof [ancillaFactor c₈.logical .x, c]) a [c] c₈ (Γ.blk + 5)
    (wd [a, ancillaFactor c₈.logical .z]).1
    (wd [a, ancillaFactor c₈.logical .z]).2 (wd [ancillaFactor c₈.logical .x, c]).1
    (wd [ancillaFactor c₈.logical .x, c]).2 wz with hfbac
  set fbab := fusedBlockM (πof [a, ancillaFactor c₇.logical .z])
    (πof [ancillaFactor c₇.logical .x, b]) a [b] c₇ (Γ.blk + 3)
    (wd [a, ancillaFactor c₇.logical .z]).1
    (wd [a, ancillaFactor c₇.logical .z]).2 (wd [ancillaFactor c₇.logical .x, b]).1
    (wd [ancillaFactor c₇.logical .x, b]).2 wz with hfbab
  have hplan : (cczPlanM πof wd a b c Γ.cur Γ.blk wx wz).1 = seqList [.stmt (.alloc .logical band),
      .stmt (.magic .cczState (.lit 1) (some band)),
      surgeryBlock ta (c₁.merged (πof ta) ta Γ.blk) (.lit (πof ta).rounds) (c₁.syndrome (wd ta).1)
        (c₁.parent (πof ta) (wd ta).1),
      surgeryBlock tb (c₂.merged (πof tb) tb (Γ.blk + 1)) (.lit (πof tb).rounds)
        (c₂.syndrome (wd tb).1) (c₂.parent (πof tb) (wd tb).1),
      surgeryBlock tc (c₃.merged (πof tc) tc (Γ.blk + 2)) (.lit (πof tc).rounds)
        (c₃.syndrome (wd tc).1) (c₃.parent (πof tc) (wd tc).1),
      readoutBlock (ancillaFactor (.add Γ.cur.logical (.lit 0)) .x) (c₄.readoutBand wx),
      readoutBlock (ancillaFactor (.add Γ.cur.logical (.lit 1)) .x) (c₅.readoutBand wx),
      readoutBlock (ancillaFactor (.add Γ.cur.logical (.lit 2)) .x) (c₆.readoutBand wx),
      .stmt (.condFrame [.bits .cRec (c₄.readoutBand wx) 0] [a]),
      .stmt (.condFrame [.bits .cRec (c₅.readoutBand wx) 0] [b]),
      .stmt (.condFrame [.bits .cRec (c₆.readoutBand wx) 0] [c]),
      .guard [.bits .cRec (c₁.selector (πof ta)) 0] fbbc,
      .guard [.bits .cRec (c₂.selector (πof tb)) 0] fbac,
      .guard [.bits .cRec (c₃.selector (πof tc)) 0] fbab,
      .guard [.bits .cRec (c₁.selector (πof ta)) 0]
        (.stmt (.condFrame [.bits .cRec (c₂.selector (πof tb)) 0] [c])),
      .guard [.bits .cRec (c₁.selector (πof ta)) 0]
        (.stmt (.condFrame [.bits .cRec (c₃.selector (πof tc)) 0] [b])),
      .guard [.bits .cRec (c₂.selector (πof tb)) 0]
        (.stmt (.condFrame [.bits .cRec (c₃.selector (πof tc)) 0] [a]))] := rfl
  rw [hplan]
  /- The logical cursors and the physical ones. -/
  have hlog : ∀ (cc : Cursors) (π₁ π₂ : Protocol) (r₁ r₂ : IdxExpr) (w : Nat),
      env.eval (cc.fused₄M π₁ π₂ r₁ r₂ w).logical = env.eval cc.logical + 1 := by
    intro cc π₁ π₂ r₁ r₂ w
    simp only [Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁, Cursors.advance,
      Env.eval_add, Env.eval_lit]
  have hphys : ∀ (cc : Cursors) (π₁ π₂ : Protocol) (r₁ r₂ : IdxExpr) (w : Nat),
      env.physAt cc.phys ≤ env.physAt (cc.fused₄M π₁ π₂ r₁ r₂ w).phys := by
    intro cc π₁ π₂ r₁ r₂ w
    simp only [Env.physAt, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hl₇ : env.frame.logical + env.eval c₇.logical = l + 3 := by
    simp only [hc₇, hc₆, hc₅, hc₄, hc₃, hc₂, hc₁, Cursors.advance, Env.eval_add, Env.eval_lit, hl]
    omega
  have hl₈ : env.frame.logical + env.eval c₈.logical = l + 4 := by rw [hc₈, hlog]; omega
  have hl₉ : env.frame.logical + env.eval c₉.logical = l + 5 := by rw [hc₉, hlog]; omega
  have hlF : env.frame.logical + env.eval cF.logical = l + 6 := by rw [hcF, hlog]; omega
  have hp₄₇ : env.physAt c₄.phys = env.physAt c₇.phys := rfl
  have hp₇₈ : env.physAt c₇.phys ≤ env.physAt c₈.phys := hphys _ _ _ _ _ _
  have hp₈₉ : env.physAt c₈.phys ≤ env.physAt c₉.phys := hphys _ _ _ _ _ _
  have hp₉F : env.physAt c₉.phys ≤ env.physAt cF.phys := hphys _ _ _ _ _ _
  /- The `CCZ` state's blocks. -/
  have hiv : logIv env band = (l, l + 3) := by
    simp only [logIv, hband, Env.eval_add, Env.eval_lit, hl, Nat.add_assoc]
  let L1 : Ledger := { L with log := (l, l + 3) :: L.log, logLive := (l, l + 3) :: L.logLive }
  have hg1 : Grows L L1 := fun j hj ↦ List.mem_cons_of_mem _ hj
  have e1 : allocBody call env (.stmt (.alloc .logical band)) L = .ok L1 := by
    show allocLog _ (logIv env _) L = _
    rw [hiv]
    exact allocLog_ok hgood.log
  have e2 : allocBody call env (.stmt (.magic .cczState (.lit 1) (some band))) L1 = .ok L1 := by
    show useLog _ (logIv env _) L1 = _
    rw [hiv]
    exact useLog_ok ⟨(l, l + 3), List.mem_cons_self .., Iv.inside_self _⟩
  have hlive : ∀ j, j < 3 → Live L1 (l + j) := by
    intro j hj
    refine ⟨(l, l + 3), List.mem_cons_self .., ?_⟩
    simp only [Iv.inside, Iv.empty, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right; omega
  have hancl : ∀ (j : Nat) (kind : FormalRV.PPM.Prog.PKind),
      (env.ground (ancillaFactor (.add Γ.cur.logical (.lit j)) kind)).2.1 = l + j := by
    intro j kind
    simp [Env.ground, ancillaFactor, hA.lfam, hl, Env.eval_lit, Env.eval_add, Nat.add_assoc]
  have hdata : ∀ f : LFactor, f.lfam ∈ fams → ¬ (env.ground f).1 = env.logicalFamily :=
    fun f hf h ↦ hA.family f.lfam hf h
  have htS : ∀ (f : LFactor) (j : Nat) (L' : Ledger), f.lfam ∈ fams → j < 3 → Grows L1 L' →
      TargetLive env [f, ancillaFactor (.add Γ.cur.logical (.lit j)) .z] L' := by
    intro f j L' hf hj hg
    intro g hg' hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hg'
    rcases hg' with rfl | rfl
    · exact absurd hfam (hdata f hf)
    · rw [hancl]; exact (hlive j hj).mono hg
  /- The three surgeries. -/
  have hgood₁ : Good env { Γ with cur := c₁ } L1 := by
    refine ⟨hgood.phys, fun i hi ↦ ?_, fun s p hs ↦ (hgood.ports s p hs).mono hg1⟩
    show i.empty = true ∨ i.2 ≤ env.frame.logical + env.eval c₁.logical
    have hle : l + 3 ≤ env.frame.logical + env.eval c₁.logical := by
      simp only [hc₁, Env.eval_add, Env.eval_lit, hl]
      omega
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr hle
    · exact (hgood.log i hi).imp id (fun h ↦ by omega)
  obtain ⟨L2, e3, hgood₂, hg2⟩ :=
    alloc_surgery call env { Γ with cur := c₁ } L1 (πof ta) ta (wd ta).1
    (wd ta).2 ⟨.lit 0, .c⟩ (hres ta env) hgood₁ (htS a 0 L1 ha (by norm_num) (Grows.refl _))
  obtain ⟨L3, e4, hgood₃, hg3⟩ := alloc_surgery call env _ L2 (πof tb) tb (wd tb).1 (wd tb).2
    ⟨.lit 0, .c⟩ (hres tb env) hgood₂ (htS b 1 L2 hb (by norm_num) hg2)
  obtain ⟨L4, e5, hgood₄, hg4⟩ := alloc_surgery call env _ L3 (πof tc) tc (wd tc).1 (wd tc).2
    ⟨.lit 0, .c⟩ (hres tc env) hgood₃ (htS c 2 L3 hc (by norm_num) (hg2.trans hg3))
  have hg14 : Grows L1 L4 := hg2.trans (hg3.trans hg4)
  /- The readouts and the frames. -/
  have eR : ∀ (j : Nat) (band' : Band), j < 3 →
      allocBody call env (readoutBlock (ancillaFactor (.add Γ.cur.logical (.lit j)) .x) band') L4 =
        .ok L4 := by
    intro j band' hj
    refine allocBody_seq (useTarget_ok fun f hf _ ↦ ?_) rfl
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    subst hf
    rw [hancl]
    exact (hlive j hj).mono hg14
  have eF : ∀ (L' : Ledger) (sels : List CSel) (f : LFactor), f.lfam ∈ fams →
      allocBody call env (.stmt (.condFrame sels [f])) L' = .ok L' := by
    intro L' sels f hf
    refine useTarget_ok fun f' hf' hfam ↦ ?_
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf'
    subst hf'
    exact absurd hfam (hdata f hf)
  have hguard : ∀ {s : List CSel} {q : Prog} {L' L'' : Ledger}, allocBody call env q L' = .ok L'' →
      allocBody call env (.guard s q) L' =
        .ok { L'' with physLive := L'.physLive, logLive := L'.logLive } := by
    intro s q L' L'' h
    simp only [allocBody, h]
  have eG : ∀ (L' : Ledger) (s₁ : List CSel) (s₂ : List CSel) (f : LFactor), f.lfam ∈ fams →
      allocBody call env (.guard s₁ (.stmt (.condFrame s₂ [f]))) L' = .ok L' := by
    intro L' s₁ s₂ f hf
    exact hguard (eF L' s₂ f hf)
  /- The fix-ups: `bc` at `c₉`, then `ac` at `c₈`, then `ab` at `c₇`. -/
  have hlog₄ : ∀ j ∈ L4.log, j.empty = true ∨ j.2 ≤ l + 3 := by
    intro j hj
    rcases hgood₄.log j hj with h | h
    · exact Or.inl h
    · right
      have e4 : env.eval c₄.logical = env.eval Γ.cur.logical + 3 := by
        simp only [hc₄, hc₃, hc₂, hc₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      change j.2 ≤ env.frame.logical + env.eval c₄.logical at h
      rw [e4] at h
      omega
  have hphys₄ : ∀ j ∈ L4.phys, j.empty = true ∨ j.2 ≤ env.physAt c₄.phys := hgood₄.phys
  have hfd : ∀ (p q : LFactor), p.lfam ∈ fams → q.lfam ∈ fams →
      ∀ f ∈ p :: [q], ¬ (env.ground f).1 = env.logicalFamily := by
    intro p q hp hq f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hdata _ hp
    · exact hdata _ hq
  obtain ⟨M5, e12, hl5, hll5, hph5⟩ :=
    alloc_fused'M call env hA.lfam c₉ (Γ.blk + 7) (πof [b, ancillaFactor c₉.logical .z])
      (πof [ancillaFactor c₉.logical .x, c]) b [c]
    (wd [b, ancillaFactor c₉.logical .z]).1 (wd [b, ancillaFactor c₉.logical .z]).2
    (wd [ancillaFactor c₉.logical .x, c]).1 (wd [ancillaFactor c₉.logical .x, c]).2 wz L4
      (hfd b c hb hc) (hres _ env) (hres _ env)
    (fun j hj ↦ (hlog₄ j hj).imp id (fun h ↦ Or.inl (by rw [hl₉]; omega)))
    (fun j hj ↦ (hphys₄ j hj).imp id (fun h ↦ Or.inl (by omega)))
  let L5 : Ledger := { M5 with physLive := L4.physLive, logLive := L4.logLive }
  have e12' : allocBody call env (.guard [.bits .cRec (c₁.selector (πof ta)) 0] fbbc) L4 = .ok L5 :=
    hguard e12
  obtain ⟨M6, e13, hl6, hll6, hph6⟩ :=
    alloc_fused'M call env hA.lfam c₈ (Γ.blk + 5) (πof [a, ancillaFactor c₈.logical .z])
      (πof [ancillaFactor c₈.logical .x, c]) a [c]
    (wd [a, ancillaFactor c₈.logical .z]).1 (wd [a, ancillaFactor c₈.logical .z]).2
    (wd [ancillaFactor c₈.logical .x, c]).1 (wd [ancillaFactor c₈.logical .x, c]).2 wz L5
      (hfd a c ha hc) (hres _ env) (hres _ env)
    (fun j hj ↦ by
      change j ∈ M5.log at hj
      rw [hl5] at hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inr (by simp only [hl₈, hl₉]; omega))
      · exact (hlog₄ j hj).imp id (fun h ↦ Or.inl (by rw [hl₈]; omega)))
    (fun j hj ↦ by
      change j ∈ M5.phys at hj
      rcases hph5 j hj with hj | ⟨h1, -⟩
      · exact (hphys₄ j hj).imp id (fun h ↦ Or.inl (by omega))
      · exact Or.inr (Or.inr h1))
  let L6 : Ledger := { M6 with physLive := L5.physLive, logLive := L5.logLive }
  have e13' : allocBody call env (.guard [.bits .cRec (c₂.selector (πof tb)) 0] fbac) L5 = .ok L6 :=
    hguard e13
  obtain ⟨M7, e14, hl7, hll7, hph7⟩ :=
    alloc_fused'M call env hA.lfam c₇ (Γ.blk + 3) (πof [a, ancillaFactor c₇.logical .z])
      (πof [ancillaFactor c₇.logical .x, b]) a [b]
    (wd [a, ancillaFactor c₇.logical .z]).1 (wd [a, ancillaFactor c₇.logical .z]).2
    (wd [ancillaFactor c₇.logical .x, b]).1 (wd [ancillaFactor c₇.logical .x, b]).2 wz L6
      (hfd a b ha hb) (hres _ env) (hres _ env)
    (fun j hj ↦ by
      change j ∈ M6.log at hj
      rw [hl6] at hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inr (by simp only [hl₇, hl₈]; omega))
      change j ∈ M5.log at hj
      rw [hl5] at hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inr (by simp only [hl₇, hl₉]; omega))
      · exact (hlog₄ j hj).imp id (fun h ↦ Or.inl (by rw [hl₇]; omega)))
    (fun j hj ↦ by
      change j ∈ M6.phys at hj
      rcases hph6 j hj with hj | ⟨h1, -⟩
      · change j ∈ M5.phys at hj
        rcases hph5 j hj with hj | ⟨h1', -⟩
        · exact (hphys₄ j hj).imp id (fun h ↦ Or.inl (by omega))
        · exact Or.inr (Or.inr (le_trans hp₈₉ h1'))
      · exact Or.inr (Or.inr h1))
  let L7 : Ledger := { M7 with physLive := L6.physLive, logLive := L6.logLive }
  have e14' : allocBody call env (.guard [.bits .cRec (c₃.selector (πof tc)) 0] fbab) L6 = .ok L7 :=
    hguard e14
  /- The whole plan, and the invariant after it. -/
  have hg47 : Grows L4 L7 := fun j hj ↦ hj
  refine ⟨L7, ?_, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun s p hs ↦ ?_⟩, hg1.trans (hg14.trans hg47)⟩
  · exact allocBody_seq e1 (allocBody_seq e2 (allocBody_seq e3 (allocBody_seq e4
      (allocBody_seq e5 (allocBody_seq (eR 0 _ (by norm_num)) (allocBody_seq (eR 1 _ (by norm_num))
      (allocBody_seq (eR 2 _ (by norm_num)) (allocBody_seq (eF _ _ a ha)
      (allocBody_seq (eF _ _ b hb) (allocBody_seq (eF _ _ c hc) (allocBody_seq e12'
      (allocBody_seq e13' (allocBody_seq e14' (allocBody_seq (eG _ _ _ c hc)
      (allocBody_seq (eG _ _ _ b hb) (eG _ _ _ a ha))))))))))))))))
  · show i.empty = true ∨ i.2 ≤ env.physAt cF.phys
    change i ∈ M7.phys at hi
    rcases hph7 i hi with hi | ⟨-, h2⟩
    · change i ∈ M6.phys at hi
      rcases hph6 i hi with hi | ⟨-, h2⟩
      · change i ∈ M5.phys at hi
        rcases hph5 i hi with hi | ⟨-, h2⟩
        · exact (hphys₄ i hi).imp id (fun h ↦ by omega)
        · exact Or.inr h2
      · exact Or.inr (le_trans h2 hp₉F)
    · exact Or.inr (le_trans h2 (le_trans hp₈₉ hp₉F))
  · show i.empty = true ∨ i.2 ≤ env.frame.logical + env.eval cF.logical
    rw [hlF]
    change i ∈ M7.log at hi
    rw [hl7] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (by simp only [hl₇]; omega)
    change i ∈ M6.log at hi
    rw [hl6] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (by simp only [hl₈]; omega)
    change i ∈ M5.log at hi
    rw [hl5] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (by simp only [hl₉]; omega)
    · exact (hlog₄ i hi).imp id (fun h ↦ by omega)
  · rcases List.mem_append.mp hs with h | h
    · obtain ⟨a, -, h⟩ := List.mem_map.mp h
      cases h
    · exact (hgood.ports s p h).mono (hg1.trans (hg14.trans hg47))

/-- **The printed fan surgery allocates as the surgery block does** (its merge and split name only
the fixed factors, its extraction the same workspace): its helper, its check ancillas and its
extraction workspace are fresh bands at the physical cursor, sized to the measurements that consume
them, used only after they are allocated; the cursor moves past all three. -/
theorem alloc_fanSurgery (call : ACall) (env : Env) (Γ : LState) (L : Ledger) (π : Protocol)
    (fixed : LTarget) (fan : Fan) (wd reserve : IdxExpr) (dst : CSite)
    (hres : env.eval wd ≤ env.eval reserve) (hgood : Good env Γ L)
    (ht : TargetLive env fixed L) :
    ∃ L', allocBody call env (fanSurgery fixed { Γ.cur.merged π fixed Γ.blk with fan := some fan }
        (.lit π.rounds) (Γ.cur.syndrome wd) (Γ.cur.parent π wd)) L = .ok L' ∧
      Good env { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
                 ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror } L' ∧ Grows L L' := by
  set m : MergedBlock := { Γ.cur.merged π fixed Γ.blk with fan := some fan } with hm
  set p := env.physAt Γ.cur.phys with hp
  set R := 2 * π.rounds with hR
  set w := env.eval wd with hw
  have eh : physIv env m.manc = (p, p + 1) := by
    simp [physIv, hm, Cursors.merged, Cursors.helper, Env.physAt, Env.eval_add, hp]; omega
  have ec : physIv env m.mcheckAnc = (p + 1, p + 1 + R) := by
    simp [physIv, hm, Cursors.merged, Cursors.checks, Env.physAt, Env.eval_add, hp, hR]; omega
  have ew : physIv env (Γ.cur.parent π wd) = (p + 1 + R, p + 1 + R + w) := by
    simp [physIv, Cursors.parent, Cursors.checks, Env.physAt, Env.eval_add, hp, hR, hw]; omega
  let L1 : Ledger := { L with phys := (p, p + 1) :: L.phys, physLive := (p, p + 1) :: L.physLive }
  let L2 : Ledger := { L1 with phys := (p + 1, p + 1 + R) :: L1.phys
                               physLive := (p + 1, p + 1 + R) :: L1.physLive }
  let L3 : Ledger := { L2 with phys := (p + 1 + R, p + 1 + R + w) :: L2.phys
                               physLive := (p + 1 + R, p + 1 + R + w) :: L2.physLive }
  have hbelow : ∀ j ∈ L.phys, j.empty = true ∨ j.2 ≤ p := hgood.phys
  have e1 : allocBody call env (.stmt (.alloc .phys m.manc)) L = .ok L1 := by
    simp only [allocBody, allocStmt]
    rw [eh]
    exact allocPhys_ok hbelow
  have e2 : allocBody call env (.stmt (.prepPlus m.manc)) L1 = .ok L1 := by
    simp only [allocBody]
    refine allocStmt_prepPlus (by simp [hm, Cursors.merged, Cursors.helper, width_add_lit]) ?_
    rw [eh]; exact List.mem_cons_self ..
  have e3 : allocBody call env (.stmt (.alloc .phys m.mcheckAnc)) L1 = .ok L2 := by
    simp only [allocBody, allocStmt]
    rw [ec]
    refine allocPhys_ok fun j hj ↦ ?_
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr (le_refl _)
    · exact (hbelow j hj).imp id (fun h ↦ by omega)
  have htL2 : TargetLive env fixed L2 := ht
  have e4 : allocBody call env (.stmt (.mergeOp fixed (some m))) L2 = .ok L2 := by
    simp only [allocBody]
    refine allocStmt_merge ?_ ?_ ?_ ?_ htL2
    · simp [hm, Cursors.merged, Cursors.helper, width_add_lit]
    · simp only [hm, Cursors.merged, Cursors.checks, Cursors.outcome]
      simp [width, Env.eval_add]
    · rw [eh]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · rw [ec]; exact List.mem_cons_self ..
  have e5 : allocBody call env (.stmt (.extract (.lit π.rounds)
      (some { extractionSite fixed m.mname (Γ.cur.syndrome wd) (Γ.cur.parent π wd) with
        efan := m.fan }))) L2 =
      .ok L3 := by
    simp only [allocBody]
    rw [allocStmt_extract (a := Γ.cur.parent π wd) rfl ?_ ?_, ew]
    · simp [width, extractionSite, Cursors.parent, Cursors.syndrome, Env.eval_add]
    · rw [ew]
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (le_refl _)
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (by show p + 1 ≤ p + 1 + R; omega)
      · exact (hbelow j hj).imp id (fun h ↦ by show j.2 ≤ p + 1 + R; omega)
  have e6 : ∀ (r : IdxExpr) (x : Option (FormalRV.QParamQEC.Syntax.CReg × Band)),
      allocBody call env (.stmt (.decode r x)) L3 = .ok L3 := fun _ _ ↦ rfl
  have e8 : allocBody call env (.stmt (.split (some { sblk := m.mname, yields := fixed }))) L3 =
      .ok L3 := by
    simp only [allocBody, allocStmt]
    exact useTarget_ok ht
  refine ⟨L3, ?_, ?_, fun j hj ↦ hj⟩
  · unfold fanSurgery
    exact allocBody_seq (allocBody_seq (allocBody_seq e1 e2) e3)
      (allocBody_seq (allocBody_seq (allocBody_seq (allocBody_seq e4 e5) (e6 _ _)) (e6 _ _)) e8)
  · have hadv : env.physAt (Γ.cur.advance π reserve).phys = p + 1 + R + env.eval reserve := by
      simp [Env.physAt, Cursors.advance, Env.eval_add, hp, hR]; omega
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ hgood.log i hi, fun s q hs ↦ hgood.ports s q hs⟩
    rw [hadv]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (by show p + 1 + R + w ≤ _; omega)
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (by show p + 1 + R ≤ _; omega)
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (by show p + 1 ≤ _; omega)
    · exact (hbelow i hi).imp id (fun h ↦ by omega)

theorem allocTrips_const (f : Nat → Ledger → AResult) (L : Ledger) (h : ∀ j, f j L = .ok L) :
    ∀ js : List Nat, allocTrips f js L = .ok L
  | [] => rfl
  | j :: js => by simp only [allocTrips, h j, allocTrips_const f L h js]

/-- **The fused gates allocate soundly**: the gate's ancilla block is fresh at the logical cursor
and prepared after it is allocated; the two surgeries allocate as surgeries do; the readout names
the ancilla block, which is live, and the frames name data blocks only.  Whatever source leaf it
lays out, and whatever ports and records it hides. -/
theorem allocSim_fused {Γ : LState} {v : VProg} {c : LFactor} {ts : LTarget}
    {ports : List IdxExpr} {recs : List CSite} {w : Nat}
    (π₁ π₂ : Protocol) (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (hc : c.lfam ∈ fams)
    (hts : ∀ f ∈ ts, f.lfam ∈ fams)
    (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
    (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂) :
    AllocSim fams R P call C bound F Γ (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w ports recs) v
      (fusedBlockM π₁ π₂ c ts Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w) := by
  intro _ env hA _ _ _ _ _ L hgood
  set l := env.frame.logical + env.eval Γ.cur.logical with hl
  have hiv : logIv env ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩ = (l, l + 1) := by
    simp only [logIv, Env.eval_add, Env.eval_lit, hl, Nat.add_assoc]
  let L0 : Ledger := { L with log := (l, l + 1) :: L.log, logLive := (l, l + 1) :: L.logLive }
  have hg0 : Grows L L0 := fun j hj ↦ List.mem_cons_of_mem _ hj
  have hlive : Live L0 l := ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  have e1 : allocBody call env
      (.stmt (.alloc .logical ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩)) L = .ok L0 := by
    show allocLog _ (logIv env _) L = _
    rw [hiv]
    exact allocLog_ok hgood.log
  have e2 : allocBody call env
      (.stmt (.prepState .plus ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩)) L0 = .ok L0 := by
    show useLog _ (logIv env _) L0 = _
    rw [hiv]
    exact useLog_ok ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  -- the ancilla block is the one at the cursor; the data factors name no logical-ancilla block
  have hancl : ∀ kind, (env.ground (ancillaFactor Γ.cur.logical kind)).2.1 = l := by
    intro kind
    simp [Env.ground, ancillaFactor, hA.lfam, hl, Env.eval_lit]
  have hdata : ∀ f : LFactor, f.lfam ∈ fams → ¬ (env.ground f).1 = env.logicalFamily :=
    fun f hf h ↦ hA.family f.lfam hf h
  have ht₁ : TargetLive env [c, ancillaFactor Γ.cur.logical .z] L0 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl
    · exact absurd hfam (hdata c hc)
    · rw [hancl]; exact hlive
  have ht₂ : TargetLive env (ancillaFactor Γ.cur.logical .x :: ts) L0 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | ⟨f', hf', rfl⟩
    · rw [hancl]; exact hlive
    · exact absurd hfam (hdata f' (hts f' hf'))
  -- the two surgeries, at the cursors past the ancilla block
  have hgood₁ : Good env { Γ with cur := Γ.cur.fused₁ } L0 := by
    refine ⟨hgood.phys, fun i hi ↦ ?_, fun s p hs ↦ (hgood.ports s p hs).mono hg0⟩
    show i.empty = true ∨ i.2 ≤ env.frame.logical + env.eval Γ.cur.fused₁.logical
    have hle : l + 1 ≤ env.frame.logical + env.eval Γ.cur.fused₁.logical := by
      simp only [Cursors.fused₁, Env.eval_add, Env.eval_lit, hl]
      omega
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr hle
    · exact (hgood.log i hi).imp id (fun h ↦ by omega)
  obtain ⟨L1, e3, hgood₂, hg1⟩ := alloc_surgery call env { Γ with cur := Γ.cur.fused₁ } L0 π₁
    [c, ancillaFactor Γ.cur.logical .z] width₁ reserve₁ ⟨.lit 0, .c⟩ (hreserve₁ env) hgood₁ ht₁
  obtain ⟨L2, e4, hgood₃, hg2⟩ := alloc_surgery call env _ L1 π₂
    (ancillaFactor Γ.cur.logical .x :: ts) width₂ reserve₂ ⟨.lit 0, .c⟩ (hreserve₂ env) hgood₂
    (ht₂.mono hg1)
  have hg02 : Grows L L2 := hg0.trans (hg1.trans hg2)
  -- the readout names the live ancilla block, and the frames data blocks
  have e5 : ∀ band : Band,
      allocBody call env (readoutBlock (ancillaFactor Γ.cur.logical .z) band) L2 = .ok L2 := by
    intro band
    refine allocBody_seq (useTarget_ok fun f hf _ ↦ ?_) rfl
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    subst hf
    rw [hancl]
    exact (hlive.mono hg1).mono hg2
  have e6 : ∀ (sels : List CSel) (fs : LTarget), (∀ f ∈ fs, f.lfam ∈ fams) →
      allocBody call env (.stmt (.condFrame sels fs)) L2 = .ok L2 := by
    intro sels fs hfs
    refine useTarget_ok fun f' hf' hfam ↦ ?_
    simp only [Env.target, List.mem_map] at hf'
    obtain ⟨f, hf, rfl⟩ := hf'
    exact absurd hfam (hdata f (hfs f hf))
  refine ⟨L2, ?_, ⟨hgood₃.phys, hgood₃.log, fun s p hs ↦ ?_⟩, hg02⟩
  · exact allocBody_seq (allocBody_seq (allocBody_seq (allocBody_seq e1 e2)
      (allocBody_seq e3 e4)) (e5 _))
      (allocBody_seq (allocBody_seq (e6 _ [c] (fun f hf ↦ by
        rw [List.mem_singleton.mp hf]; exact hc)) (e6 _ ts hts)) (e6 _ ts hts))
  · rcases List.mem_append.mp hs with h | h
    · obtain ⟨a, -, h⟩ := List.mem_map.mp h
      cases h
    · exact (hgood.ports s p h).mono hg02

/-- **The printed fan block allocates soundly**, as the fused gate does: its second surgery is the
printed fan surgery (`alloc_fanSurgery`), and its frame loop names data blocks only. -/
theorem allocSim_fan {Γ : LState} {v : VProg} {c : LFactor} {fan : Fan} {gname : String}
    {ports : List IdxExpr} {recs : List CSite} {w : Nat}
    (π₁ π₂ : Protocol) (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (hc : c.lfam ∈ fams)
    (hts : fan.factor.lfam ∈ fams)
    (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
    (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂) :
    AllocSim fams R P call C bound F Γ (Γ.afterFanM π₁ π₂ reserve₁ reserve₂ w ports recs) v
      (fanBlockM π₁ π₂ c fan gname Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w) := by
  intro _ env hA _ _ _ _ _ L hgood
  set l := env.frame.logical + env.eval Γ.cur.logical with hl
  have hiv : logIv env ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩ = (l, l + 1) := by
    simp only [logIv, Env.eval_add, Env.eval_lit, hl, Nat.add_assoc]
  let L0 : Ledger := { L with log := (l, l + 1) :: L.log, logLive := (l, l + 1) :: L.logLive }
  have hg0 : Grows L L0 := fun j hj ↦ List.mem_cons_of_mem _ hj
  have hlive : Live L0 l := ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  have e1 : allocBody call env
      (.stmt (.alloc .logical ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩)) L = .ok L0 := by
    show allocLog _ (logIv env _) L = _
    rw [hiv]
    exact allocLog_ok hgood.log
  have e2 : allocBody call env
      (.stmt (.prepState .plus ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩)) L0 = .ok L0 := by
    show useLog _ (logIv env _) L0 = _
    rw [hiv]
    exact useLog_ok ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  -- the ancilla block is the one at the cursor; the data factors name no logical-ancilla block
  have hancl : ∀ kind, (env.ground (ancillaFactor Γ.cur.logical kind)).2.1 = l := by
    intro kind
    simp [Env.ground, ancillaFactor, hA.lfam, hl, Env.eval_lit]
  have hdata : ∀ f : LFactor, f.lfam ∈ fams → ¬ (env.ground f).1 = env.logicalFamily :=
    fun f hf h ↦ hA.family f.lfam hf h
  have ht₁ : TargetLive env [c, ancillaFactor Γ.cur.logical .z] L0 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl
    · exact absurd hfam (hdata c hc)
    · rw [hancl]; exact hlive
  have ht₂ : TargetLive env [ancillaFactor Γ.cur.logical .x] L0 := by
    intro f hf _
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    subst hf
    rw [hancl]; exact hlive
  -- the two surgeries, at the cursors past the ancilla block
  have hgood₁ : Good env { Γ with cur := Γ.cur.fused₁ } L0 := by
    refine ⟨hgood.phys, fun i hi ↦ ?_, fun s p hs ↦ (hgood.ports s p hs).mono hg0⟩
    show i.empty = true ∨ i.2 ≤ env.frame.logical + env.eval Γ.cur.fused₁.logical
    have hle : l + 1 ≤ env.frame.logical + env.eval Γ.cur.fused₁.logical := by
      simp only [Cursors.fused₁, Env.eval_add, Env.eval_lit, hl]
      omega
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr hle
    · exact (hgood.log i hi).imp id (fun h ↦ by omega)
  obtain ⟨L1, e3, hgood₂, hg1⟩ := alloc_surgery call env { Γ with cur := Γ.cur.fused₁ } L0 π₁
    [c, ancillaFactor Γ.cur.logical .z] width₁ reserve₁ ⟨.lit 0, .c⟩ (hreserve₁ env) hgood₁ ht₁
  obtain ⟨L2, e4, hgood₃, hg2⟩ := alloc_fanSurgery call env _ L1 π₂
    [ancillaFactor Γ.cur.logical .x] fan width₂ reserve₂ ⟨.lit 0, .c⟩ (hreserve₂ env) hgood₂
    (ht₂.mono hg1)
  have hg02 : Grows L L2 := hg0.trans (hg1.trans hg2)
  -- the readout names the live ancilla block, and the frames data blocks
  have e5 : ∀ band : Band,
      allocBody call env (readoutBlock (ancillaFactor Γ.cur.logical .z) band) L2 = .ok L2 := by
    intro band
    refine allocBody_seq (useTarget_ok fun f hf _ ↦ ?_) rfl
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    subst hf
    rw [hancl]
    exact (hlive.mono hg1).mono hg2
  have e6 : ∀ (sels : List CSel) (fs : LTarget), (∀ f ∈ fs, f.lfam ∈ fams) →
      allocBody call env (.stmt (.condFrame sels fs)) L2 = .ok L2 := by
    intro sels fs hfs
    refine useTarget_ok fun f' hf' hfam ↦ ?_
    simp only [Env.target, List.mem_map] at hf'
    obtain ⟨f, hf, rfl⟩ := hf'
    exact absurd hfam (hdata f (hfs f hf))
  -- the frame loop: every trip's frames name the member, a data block
  have e7 : allocBody call env
    (.forRange fan.binder fan.lo fan.hi (.forRange gname (.lit 0) fan.mask
      (.seq (.stmt (.condFrame [.bits .cRec (Γ.cur.fused₁.selector π₁) 0] [fan.factor]))
        (.stmt (.condFrame [.bits .cRec ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) 0]
          [fan.factor]))))) L2 = .ok L2 := by
    show allocTrips _ _ L2 = _
    refine allocTrips_const _ L2 (fun j ↦ ?_) _
    show allocTrips _ _ L2 = _
    refine allocTrips_const _ L2 (fun j' ↦ ?_) _
    refine allocBody_seq (useTarget_ok fun f' hf' hfam ↦ ?_) (useTarget_ok fun f' hf' hfam ↦ ?_)
    · simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hf'
      subst hf'
      exact absurd hfam (hdata fan.factor hts)
    · simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hf'
      subst hf'
      exact absurd hfam (hdata fan.factor hts)
  refine ⟨L2, ?_, ⟨hgood₃.phys, hgood₃.log, fun s p hs ↦ ?_⟩, hg02⟩
  · exact allocBody_seq (allocBody_seq (allocBody_seq (allocBody_seq e1 e2)
      (allocBody_seq e3 e4)) (e5 _))
      (allocBody_seq (e6 _ [c] (fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact hc)) e7)
  · rcases List.mem_append.mp hs with h | h
    · obtain ⟨a, -, h⟩ := List.mem_map.mp h
      cases h
    · exact (hgood.ports s p h).mono hg02

/-- **The `H` gadget allocates soundly**: its ancilla block is fresh at the logical cursor and
prepared after it is allocated; the three surgeries allocate as surgeries do; the readout names
the ancilla block, which is live, and the frames name the data block only. -/
theorem allocSim_had {Γ : LState} {v : VProg} {q : LFactor} {ports : List IdxExpr}
    {recs : List CSite} {w : Nat}
    (π₁ π₂ π₃ : Protocol) (width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ : IdxExpr)
    (hq : q.lfam ∈ fams) (hreserve₁ : ∀ env : Env, env.eval width₁ ≤ env.eval reserve₁)
    (hreserve₂ : ∀ env : Env, env.eval width₂ ≤ env.eval reserve₂)
    (hreserve₃ : ∀ env : Env, env.eval width₃ ≤ env.eval reserve₃) :
    AllocSim fams R P call C bound F Γ
    (Γ.afterHadM π₁ π₂ π₃ reserve₁ reserve₂ reserve₃ w ports recs) v
      (hadBlockM π₁ π₂ π₃ q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w) := by
  intro _ env hA _ _ _ _ _ L hgood
  set l := env.frame.logical + env.eval Γ.cur.logical with hl
  have hiv : logIv env ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩ = (l, l + 1) := by
    simp only [logIv, Env.eval_add, Env.eval_lit, hl, Nat.add_assoc]
  let L0 : Ledger := { L with log := (l, l + 1) :: L.log, logLive := (l, l + 1) :: L.logLive }
  have hg0 : Grows L L0 := fun j hj ↦ List.mem_cons_of_mem _ hj
  have hlive : Live L0 l := ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  have e1 : allocBody call env
      (.stmt (.alloc .logical ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩)) L = .ok L0 := by
    show allocLog _ (logIv env _) L = _
    rw [hiv]
    exact allocLog_ok hgood.log
  have e2 : allocBody call env
      (.stmt (.prepState .plus ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩)) L0 = .ok L0 := by
    show useLog _ (logIv env _) L0 = _
    rw [hiv]
    exact useLog_ok ⟨(l, l + 1), List.mem_cons_self .., Iv.inside_self _⟩
  have hancl : ∀ kind, (env.ground (ancillaFactor Γ.cur.logical kind)).2.1 = l := by
    intro kind
    simp [Env.ground, ancillaFactor, hA.lfam, hl, Env.eval_lit]
  have hdata : ∀ f : LFactor, f.lfam ∈ fams → ¬ (env.ground f).1 = env.logicalFamily :=
    fun f hf h ↦ hA.family f.lfam hf h
  have hqX : q.asX.lfam ∈ fams := hq
  have ht₁ : TargetLive env [q.asX, ancillaFactor Γ.cur.logical .z] L0 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl
    · exact absurd hfam (hdata q.asX hqX)
    · rw [hancl]; exact hlive
  have hgood₁ : Good env { Γ with cur := Γ.cur.fused₁ } L0 := by
    refine ⟨hgood.phys, fun i hi ↦ ?_, fun s p hs ↦ (hgood.ports s p hs).mono hg0⟩
    show i.empty = true ∨ i.2 ≤ env.frame.logical + env.eval Γ.cur.fused₁.logical
    have hle : l + 1 ≤ env.frame.logical + env.eval Γ.cur.fused₁.logical := by
      simp only [Cursors.fused₁, Env.eval_add, Env.eval_lit, hl]
      omega
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr hle
    · exact (hgood.log i hi).imp id (fun h ↦ by omega)
  obtain ⟨L1, e3, hgood₂, hg1⟩ := alloc_surgery call env { Γ with cur := Γ.cur.fused₁ } L0 π₁
    [q.asX, ancillaFactor Γ.cur.logical .z] width₁ reserve₁ ⟨.lit 0, .c⟩ (hreserve₁ env) hgood₁
    ht₁
  have ht₂ : TargetLive env [q] L1 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    subst hf
    exact absurd hfam (hdata q hq)
  obtain ⟨L2, e4, hgood₃, hg2⟩ := alloc_surgery call env _ L1 π₂ [q] width₂ reserve₂ ⟨.lit 0, .c⟩
    (hreserve₂ env) hgood₂ ht₂
  have ht₃ : TargetLive env [ancillaFactor Γ.cur.logical .x, q.asX] L2 := by
    intro f hf hfam
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with rfl | rfl
    · rw [hancl]; exact (hlive.mono hg1).mono hg2
    · exact absurd hfam (hdata q.asX hqX)
  obtain ⟨L3, e5, hgood₄, hg3⟩ := alloc_surgery call env _ L2 π₃
    [ancillaFactor Γ.cur.logical .x, q.asX] width₃ reserve₃ ⟨.lit 0, .c⟩ (hreserve₃ env) hgood₃ ht₃
  have hg03 : Grows L L3 := hg0.trans (hg1.trans (hg2.trans hg3))
  have eR : ∀ band : Band,
      allocBody call env (readoutBlock (ancillaFactor Γ.cur.logical .z) band) L3 = .ok L3 := by
    intro band
    refine allocBody_seq (useTarget_ok fun f hf _ ↦ ?_) rfl
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    subst hf
    rw [hancl]
    exact ((hlive.mono hg1).mono hg2).mono hg3
  have eF : ∀ (L' : Ledger) (sels : List CSel) (f : LFactor), f.lfam ∈ fams →
      allocBody call env (.stmt (.condFrame sels [f])) L' = .ok L' := by
    intro L' sels f hf
    refine useTarget_ok fun f' hf' hfam ↦ ?_
    simp only [Env.target, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hf'
    subst hf'
    exact absurd hfam (hdata f hf)
  refine ⟨L3, ?_, ⟨hgood₄.phys, hgood₄.log, fun s p hs ↦ ?_⟩, hg03⟩
  · exact allocBody_seq (allocBody_seq (allocBody_seq (allocBody_seq e1 e2)
      (allocBody_seq e3 (allocBody_seq e4 (eF _ _ q.asX hqX))))
      (allocBody_seq e5 (eR _)))
      (allocBody_seq (allocBody_seq (eF _ _ q.asX hqX) (eF _ _ q.asX hqX))
        (allocBody_seq (eF _ _ q hq) (eF _ _ q hq)))
  · rcases List.mem_append.mp hs with h | h
    · obtain ⟨a, -, h⟩ := List.mem_map.mp h
      cases h
    · exact (hgood.ports s p h).mono hg03

end rules3

/-! ## §9. The main theorem -/

section main

variable {fams : List String} {R : String → List String} {P : VarEnv} {π : Protocol}
    {ck : String → Nat} {πm : ProtocolM} {sums : String → Option GSum}

variable (fams R P sums) in
/-- The call walk allocates soundly for every summarised gadget at every call site whose rank
lies below `bound`: from any state into the call rule's final state. -/
def AllocCallsOK (call : ACall) (bound : Nat) : Prop :=
  ∀ g sg, sums g = some sg → ∀ (Γ : LState) (args : List IdxExpr) (δ : IdxExpr),
    sg.params.length = args.length → args.all srcFree = true → srcFree δ = true →
      AllocSim fams R P call (.add (sg.callRank args δ) (.lit 1)) bound [] Γ
        (Γ.afterCall sg args δ) (.call g args δ) (.call g (callActualsM fams args δ Γ.cur))

variable (fams R P sums) in
/-- The same for every self-call of a recursive gadget, wherever its rank formal is nonzero. -/
def AllocSelfCallsOK (call : ACall) (bound : Nat) : Prop :=
  ∀ g sg ri, sums g = some sg → sg.recur = some ri → ∀ (Γ : LState) (args : List IdxExpr)
    (δ : IdxExpr), sg.params.length = args.length → args.all srcFree = true → srcFree δ = true →
      AllocSim fams R P call (.add (sg.callRank args δ) (.lit 1)) bound [.nz (.var ri.rank)] Γ
        (Γ.afterSelfCall sg ri args δ) (.call g args δ) (.call g (callActualsM fams args δ Γ.cur))

/-- **The layout rules allocate soundly**, given the calls they make. -/
theorem lays_alloc {call : ACall} {bound : Nat}
    (hcalls : AllocCallsOK fams R P sums call bound)
    (hself : AllocSelfCallsOK fams R P sums call bound)
    {C : IdxExpr} {F : List Fact} {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fams πm ck sums C F Γ v q Γ') : AllocSim fams R P call C bound F Γ Γ' v q := by
  induction h with
  | skip => intro _ _ _ _ _ _ _ _ L hgood; exact ⟨L, rfl, hgood, Grows.refl L⟩
  | seq _ _ iha ihb =>
      intro vctx env hA hvis hglob hbind hF hC L hgood
      obtain ⟨L₁, h1, g1, r1⟩ := iha vctx env hA (hvis.mono fun x hx ↦ vbelow_append_left hx)
        hglob (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_append_left hx'))
        hF hC L hgood
      obtain ⟨L₂, h2, g2, r2⟩ := ihb vctx env hA (hvis.mono fun x hx ↦ vbelow_append_right hx)
        hglob (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_append_right hx'))
        hF hC L₁ g1
      exact ⟨L₂, allocBody_seq h1 h2, g2, r1.trans r2⟩
  | measure width reserve ht _ _ _ hres => exact allocSim_measure width reserve ht hres
  | measureStore width reserve ht _ _ _ hres => exact allocSim_measureStore width reserve ht hres
  | readout ht _ _ _ _ _ => exact allocSim_readout ht
  | readoutStore ht _ _ _ _ _ => exact allocSim_readoutStore ht
  | fused w₁ r₁ w₂ r₂ hc ht _ _ _ _ _ _ _ hr₁ hr₂ _ _ _ =>
      exact allocSim_fused _ _ w₁ r₁ w₂ r₂ hc
        (fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ht) hr₁ hr₂
  | fusedH w₁ r₁ w₂ r₂ hc ht _ _ _ _ _ _ _ _ hr₁ hr₂ _ _ _ =>
      exact allocSim_fused _ _ w₁ r₁ w₂ r₂ hc
        (fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ht) hr₁ hr₂
  | fusedPair w₁ r₁ w₂ r₂ hc ht hu _ _ _ _ _ _ _ hr₁ hr₂ _ _ _ =>
      exact allocSim_fused _ _ w₁ r₁ w₂ r₂ hc (fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact ht
        · exact hu) hr₁ hr₂
  | hadamard w₁ r₁ w₂ r₂ w₃ r₃ hq _ _ _ _ _ _ _ _ _ hr₁ hr₂ hr₃ _ _ _ =>
      exact allocSim_had _ _ _ w₁ r₁ w₂ r₂ w₃ r₃ hq hr₁ hr₂ hr₃
  | ccz wd ha hb hc _ _ _ _ _ _ _ hres _ _ _ _ _ =>
      exact allocSim_ccz πm.at wd ha hb hc hres
  | toffoli _ _ _ _ _ _ _ _ _ _ hbody ih => exact allocSim_toff (lays_pmasks hbody) ih
  | frame ht _ => exact allocSim_frame ht
  | condFrame ht _ _ _ => exact allocSim_condFrame ht
  | condFrameSrc ht _ _ _ => exact allocSim_condFrame ht
  | guard _ _ _ ih => exact allocSim_guard ih
  | guardSrc _ _ _ ih => exact allocSim_guard ih
  | ite g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC ha hb hgv₁ hev₂ iha ihb =>
      exact allocSim_ite hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC ha hb hgv₁ hev₂ iha ihb
  | iteTrue _ _ ih =>
      intro vctx env hA hvis hglob hbind
      exact ih vctx env hA (hvis.mono fun x hx ↦ vbelow_ite_left hx) hglob
        (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_ite_left hx'))
  | iteFalse _ _ ih =>
      intro vctx env hA hvis hglob hbind
      exact ih vctx env hA (hvis.mono fun x hx ↦ vbelow_ite_right hx) hglob
        (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_ite_right hx'))
  | forRange W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC _ _ _ hpitch _ _ ih =>
      exact allocSim_forRange hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC hpitch ih
  | forDown W hvd hk hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC _ hpitch _ _ ih =>
      exact allocSim_forDown hvd hk hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC hpitch ih
  | @call F Γ g args δ sg hfind hlen hargs hδ hrank =>
      intro vctx env hA hvis hglob hbind hF hC
      exact hcalls g sg hfind Γ args δ hlen hargs hδ vctx env hA hvis hglob hbind
        (fun _ h ↦ absurd h List.not_mem_nil)
        (by have := hrank env hF; rw [Env.eval_add, Env.eval_lit]; omega)
  | prepare _ => exact allocSim_prepare
  | rotate ht _ _ => exact allocSim_rotate ht
  | @selfCall F Γ g args δ sg ri hfind hrec hlen hargs hδ hrank hpos =>
      intro vctx env hA hvis hglob hbind hF hC
      exact hself g sg ri hfind hrec Γ args δ hlen hargs hδ vctx env hA hvis hglob hbind
        (fun f hf ↦ by
          rcases List.mem_singleton.mp hf with rfl
          exact hpos env hF)
        (by have := hrank env hF; rw [Env.eval_add, Env.eval_lit]; omega)
  | fanArm _ _ _ w₁ r₁ w₂ r₂ hc ht _ _ _ _ _ _ _ _ _ _ _ _ _ hr₁ hr₂ _ _ _ =>
      exact allocSim_fan _ _ w₁ r₁ w₂ r₂ hc ht hr₁ hr₂
  | fan _ _ _ ih =>
      intro vctx env hA hvis hglob hbind
      exact ih vctx env hA (by simpa [vbelow, vcalls, fanV] using hvis) hglob
        (by simp [vbinders, vbelow, vcalls, fanV])
  | conv _ hc ih =>
      intro vctx env hA hvis hglob hbind hF hC L hgood
      obtain ⟨L', h1, h2, h3⟩ := ih vctx env hA hvis hglob hbind hF hC L hgood
      exact ⟨L', h1, Good.conv (hc env) h2, h3⟩


/-! ## §10. Calls -/

/-- **Self-calls allocate as ordinary calls**: at nonzero rank the solved recurrence reserves
exactly the callee's footprint, and the self-call leaves no port of the callee bound. -/
theorem allocSelfCallsOK_of_callsOK {vgs : List VGadget} {qgs : List Gadget}
    (hlaid : GadgetsLaid fams πm ck sums R vgs qgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) {call : ACall} {n : Nat}
    (hcalls : AllocCallsOK fams R P sums call n) : AllocSelfCallsOK fams R P sums call n := by
  intro g sg ri hfind hrec Γ args δ hlen hargs hδ vctx env hA hvis hglob hbind hF hC L hgood
  obtain ⟨L2, hrun, hgood2, hgrow⟩ := hcalls g sg hfind Γ args δ hlen hargs hδ vctx env hA hvis
    hglob hbind (fun _ h ↦ absurd h List.not_mem_nil) hC L hgood
  obtain ⟨_, _, _, _, _, _, _, hpar, _, _, hfv, _, hrc⟩ := hlaid g sg hfind
  have hvis' : Visible (R g) P vctx := hvis.mono fun x hx ↦ by simp [vbelow, vcalls, hx]
  obtain ⟨hcert, hsfv, _⟩ := hrc ri hrec
  have hr0 : env.eval (.var ri.rank) ≠ 0 := hF _ (List.mem_singleton_self _)
  have hce := hcert (calleeEnv env sg.params args δ Γ.cur)
  have hcl := fun e (he : ∀ x ∈ e.freeVars [], x ∈ sg.params ∨ x = rvDatabase ∨ x ∈ R g) ↦
    callee_eval hA hvis' hglob (hRg g) sg.params args δ Γ.cur hlen (fun x hx ↦ (hpar x hx).1)
      (fun x hx ↦ (hpar x hx).2) e he
  have hres : ∀ w : IdxExpr, env.eval (selfReserve ri.rank w) = env.eval w := by
    intro w
    simp only [selfReserve, Env.eval_mul, Env.eval_sub, Env.eval_lit]
    have : 1 - (1 - (env.eval (.var ri.rank) - 0)) = 1 := by omega
    rw [this, Nat.one_mul]
  have hFv : ∀ x ∈ sg.finish.cur.freeVars, x ∈ sg.params ∨ x = rvDatabase ∨ x ∈ R g :=
    fun x hx ↦ hfv x (by simp only [LState.freeVars, List.mem_append]; exact .inl (.inl hx))
  have hphys : env.eval (Γ.afterSelfCall sg ri args δ).cur.phys =
      env.eval (Γ.afterCall sg args δ).cur.phys := by
    simp only [LState.afterSelfCall, LState.afterCall, Cursors.plus, RecInfo.reservation,
      Cursors.inst, Env.eval_add, hres]
    rw [← hcl _ (fun x hx ↦ hsfv x (by simp [Cursors.freeVars, hx])),
      ← hcl _ (fun x hx ↦ hFv x (by simp [Cursors.freeVars, hx])), hce.2.1]
  have hlogs : env.eval (Γ.afterSelfCall sg ri args δ).cur.logical =
      env.eval (Γ.afterCall sg args δ).cur.logical := by
    simp only [LState.afterSelfCall, LState.afterCall, Cursors.plus, RecInfo.reservation,
      Cursors.inst, Env.eval_add, hres]
    rw [← hcl _ (fun x hx ↦ hsfv x (by simp [Cursors.freeVars, hx])),
      ← hcl _ (fun x hx ↦ hFv x (by simp [Cursors.freeVars, hx])), hce.2.2.1]
  refine ⟨L2, hrun, hgood2.moveTo hgood hgrow ?_ ?_ ?_, hgrow⟩
  · exact le_of_eq (by simp only [Env.physAt, hphys])
  · exact le_of_eq (by rw [hlogs])
  · intro s q hs
    rcases List.mem_append.mp hs with h | hs
    · exact absurd h (not_bound_barriers _ s q)
    · exact ⟨hs, rfl⟩


/-- **The call walk allocates soundly** at every call whose rank is below the budget. -/
theorem allocCallsOK_fuel {vgs : List VGadget} {qgs : List Gadget}
    (hlaid : GadgetsLaid fams πm ck sums R vgs qgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) :
    ∀ n, AllocCallsOK fams R P sums (allocCall qgs n) n := by
  intro n
  induction n with
  | zero =>
      intro g sg _ Γ args δ _ _ _ vctx env _ _ _ _ _ hC
      rw [Env.eval_add, Env.eval_lit] at hC
      omega
  | succ n ih =>
      intro g sg hfind Γ args δ hlen hargs hδ vctx env hA hvis hglob _ _ hC L hgood
      obtain ⟨vg, qg, hvf, hqf, hparams, hform, ⟨qb, hlays, hconv⟩, hpar, hbinders, hnb, hfv, hdep,
        _⟩ := hlaid g sg hfind
      have hvis' : Visible (R g) P vctx := hvis.mono fun x hx ↦ by simp [vbelow, vcalls, hx]
      have hnb' : ∀ x ∈ vg.params, x ∉ vbelow R vg.body := fun x hx ↦ hnb x (hparams ▸ hx)
      have hlen2 : vg.params.length = args.length := hparams ▸ hlen
      have hbase : ∀ x ∈ vg.params, x ∉ baseNames := fun x hx ↦ (hpar x (hparams ▸ hx)).1
      have hAc := agrees_callee hA hglob vg args δ Γ.cur hargs hδ hlen2 hbase
      rw [hparams] at hAc
      have hcl := fun e (he : ∀ x ∈ e.freeVars [], x ∈ sg.params ∨ x = rvDatabase ∨ x ∈ R g) ↦
        callee_eval hA hvis' hglob (hRg g) sg.params args δ Γ.cur hlen (fun x hx ↦ (hpar x hx).1)
          (fun x hx ↦ (hpar x hx).2) e he
      have hceil : (calleeEnv env sg.params args δ Γ.cur).eval sg.ceiling ≤ n := by
        rw [hcl sg.ceiling (fun x hx ↦ by
          simp only [GSum.ceiling, NExpr.freeVars, List.nil_append] at hx
          exact hdep x hx)]
        rw [Env.eval_add, Env.eval_lit] at hC
        show env.eval (sg.callRank args δ) ≤ n
        omega
      have hstart : Good (calleeEnv env sg.params args δ Γ.cur)
          ⟨zeroCursors, [], [], 0, sg.finish.mirror⟩ L := by
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun s q hs ↦ absurd hs List.not_mem_nil⟩
        · have := hgood.phys i hi
          simpa [Env.physAt, calleeEnv, zeroCursors, Env.eval_lit] using this
        · have := hgood.log i hi
          simpa [calleeEnv, zeroCursors, Env.eval_lit] using this
      obtain ⟨L2, hrun, hgood2, hgrow⟩ := lays_alloc ih (allocSelfCallsOK_of_callsOK hlaid hRg ih)
        hlays (staticCtx P vctx vg args δ) (calleeEnv env sg.params args δ Γ.cur) hAc
        (static_visible R P vctx vg args δ hlen2 hnb') (by simp [calleeEnv, hglob]) hbinders
        (fun _ h ↦ absurd h List.not_mem_nil) hceil L hstart
      refine ⟨L2, ?_, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun s q hs ↦ ?_⟩, hgrow⟩
      · show allocCall qgs (n + 1) env g (callActualsM fams args δ Γ.cur) L = _
        simp only [allocCall, hqf,
          enter_eq env qg fams sg.params args δ Γ.cur hform hlen (fun x hx ↦ (hpar x hx).1)]
        rw [allocRun_eq, allocBody_conv (allocCall_respects qgs n) hconv]
        exact hrun
      · have hp : (calleeEnv env sg.params args δ Γ.cur).physAt sg.finish.cur.phys =
            env.physAt (Γ.afterCall sg args δ).cur.phys := by
          simp only [Env.physAt]
          rw [hcl sg.finish.cur.phys (fun x hx ↦ hfv x (phys_mem_freeVars hx))]
          simp only [calleeEnv, LState.afterCall, Cursors.plus, Cursors.inst, Env.eval_add]
          omega
        rw [← hp]
        exact hgood2.phys i hi
      · have hl : (calleeEnv env sg.params args δ Γ.cur).frame.logical +
            (calleeEnv env sg.params args δ Γ.cur).eval sg.finish.cur.logical =
            env.frame.logical + env.eval (Γ.afterCall sg args δ).cur.logical := by
          rw [hcl sg.finish.cur.logical (fun x hx ↦ hfv x (logical_mem_freeVars hx))]
          simp only [calleeEnv, LState.afterCall, Cursors.plus, Cursors.inst, Env.eval_add]
          omega
        rw [← hl]
        exact hgood2.log i hi
      · simp only [LState.afterCall, List.mem_append] at hs
        rcases hs with hs | hs
        · obtain ⟨e, he, hinst⟩ := List.mem_map.mp hs
          cases e with
          | barrier _ => cases hinst
          | frozen _ _ => cases hinst
          | mask _ => cases hinst
          | bound s0 p0 =>
              simp only [PEntry.inst, PEntry.bound.injEq] at hinst
              obtain ⟨_, rfl⟩ := hinst
              have hlive := hgood2.ports s0 p0 he
              have hq : (calleeEnv env sg.params args δ Γ.cur).frame.logical +
                  (calleeEnv env sg.params args δ Γ.cur).eval p0 =
                  env.frame.logical + env.eval (.add Γ.cur.logical
                    (p0.subst (callSubst sg.params args δ))) := by
                rw [hcl p0 (fun x hx ↦ hfv x (ports_mem_freeVars
                  (List.mem_flatMap.mpr ⟨_, he, by simp [PEntry.freeVars, hx]⟩)))]
                simp only [calleeEnv, Env.eval_add]
                omega
              rw [← hq]
              exact hlive
        · exact (hgood.ports s q hs).mono hgrow

/-! ## §11. Programs -/

/-- **The printed program allocates soundly**, at every parameter point and every budget above
its rank ceiling: the allocation walk of the printed body, calls included, succeeds from the
empty ledger, so every allocation site takes a fresh band and every ancilla a statement names
was allocated before it, is in scope, and is sized to its measurements; and every band lies
below the layout's final cursors. -/
theorem ledger_sound (hfam : ∀ F ∈ fams, F ≠ "LogicalAncilla") {vgs : List VGadget}
    {qgs : List Gadget} (hlaid : GadgetsLaid fams πm ck sums R vgs qgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    {v : VProg} {q q2 : Prog} {C : IdxExpr} {Γ2 : LState} {mir : List FormalRV.QParamPPM.CReg}
    (hlays : Lays fams πm ck sums C [] ⟨zeroCursors, [], [], 0, mir⟩ v q Γ2)
    (hconv : Conv.conv q q2 = true) (hbind : ∀ x ∈ vbinders v, x ∉ vbelow R v)
    (env : VarEnv) (aenv : ArrEnv)
    (hC : (qenv { env := env, aenv := aenv, base := 0 }).eval C ≤ fuel) :
    ∃ L, allocRun qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) q2 {} = .ok L ∧
      Good (qenv { env := env, aenv := aenv, base := 0 }) Γ2 L := by
  have hcalls := allocCallsOK_fuel (P := env) hlaid hRg fuel
  obtain ⟨L, hrun, hgood, _⟩ := lays_alloc hcalls (allocSelfCallsOK_of_callsOK hlaid hRg hcalls)
    hlays { env := env, aenv := aenv, base := 0 } _ (agrees_qenv _ hfam) (fun _ _ _ ↦ rfl) rfl
    hbind (fun _ h ↦ absurd h List.not_mem_nil) hC {}
    ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil,
      fun _ _ h ↦ absurd h List.not_mem_nil⟩
  refine ⟨L, ?_, hgood⟩
  rw [allocRun_eq, allocBody_conv (allocCall_respects qgs fuel) hconv]
  exact hrun

end main

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean ledger_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean lays_alloc
open FormalRV.Compile.Passes.LayoutM in
#verify_clean allocCallsOK_fuel
open FormalRV.Compile.Passes.LayoutM in
#verify_clean allocSelfCallsOK_of_callsOK
open FormalRV.Compile.Passes.LayoutM in
#verify_clean allocSim_fused
open FormalRV.Compile.Passes.LayoutM in
#verify_clean allocSim_had
open FormalRV.Compile.Passes.LayoutM in
#verify_clean allocSim_ccz
