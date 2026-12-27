import FormalRV.Descent.Passes.Ground.GroundSource
import FormalRV.Descent.Passes.Ground.GroundLower
import FormalRV.Descent.Passes.Ground.GroundScope
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProgramBranches
import FormalRV.QParamSpecPPM.AllocatorTransport.AllocatedAssociation
import FormalRV.Descent.Passes.Observable.ObsCapsule

/-!
# Ground packets

At one parameter point a compilation fact has three columns, as in
`ScopedProgramComposition.Packet`: the source is compared with a command by a lowering relation
`L` (`Lowers`; for `GP` it is the source's execution `GAt`, fuel-free), the scoped ground
target allocates to a command, and the two are related by a region contract.  The contract is an
observable capsule (`OCapsule`): the target lowers the source channel up to junk on fresh
resources, within an error that every observable of norm at most one can see.  Errors ADD under
sequencing.  The target is a LIST of scoped ground instructions — a ground program is flat — so
sequencing is list append, reconciled with the allocator's `App` nesting by
`AllocatedAssociation.Shape`.

Composition: sequence, `skip`, source congruence (`Related`), `embed`, a decided `if`, and the
three unrolled loop forms, each trip at its own binder value and with its own region.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.SourceSequenceAssociation (Related)
open FormalRV.QParamSpecPPM.AllocatedAssociation (Shape)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-- **A ground packet** at one parameter point, against a lowering relation `L`.  The source is
compared at the parameter point `env` with the command `Cs` (`L env off src Cs`); the scoped
ground target is literal, so its allocation is read at the empty environment; the target is one
observable capsule for the channel of `Cs`. -/
structure GPR (cfg : Placement) (before after : ACursor) (ae : ArrEnv)
    (dim : Nat) (L : VarEnv → Nat → Circ → BaseCom dim → Prop) (env : VarEnv)
    (off D M lo hi : Nat) (src : Circ) (T : List QParamPPMAST)
    (Cp Cs : BaseCom dim) (ε : ℝ) : Prop where
  source : L env off src Cs
  allocated : AllocatedAs cfg before after ae dim [] (QParamPPMAST.seqAll T) Cp
  region : OCapsule dim D M lo hi Cp (c_eval Cs) ε

/-- **A ground packet** for the source's own execution: `GPR` at the relation `GAt gs ae dim`. -/
abbrev GP (gs : GadgetEnv) (cfg : Placement) (before after : ACursor) (ae : ArrEnv)
    (dim : Nat) (env : VarEnv) (off D M lo hi : Nat) (src : Circ) (T : List QParamPPMAST)
    (Cp Cs : BaseCom dim) (ε : ℝ) : Prop :=
  GPR cfg before after ae dim (GAt gs ae dim) env off D M lo hi src T Cp Cs ε

/-- A packet for the source's execution is a packet for every lowering relation. -/
theorem GPR.of_gat {gs : GadgetEnv} {cfg : Placement} {before after : ACursor} {ae : ArrEnv}
    {dim : Nat} {L : VarEnv → Nat → Circ → BaseCom dim → Prop} [Lowers gs ae dim L]
    {env : VarEnv} {off D M lo hi : Nat} {src : Circ} {T : List QParamPPMAST}
    {Cp Cs : BaseCom dim} {ε : ℝ}
    (h : GP gs cfg before after ae dim env off D M lo hi src T Cp Cs ε) :
    GPR cfg before after ae dim L env off D M lo hi src T Cp Cs ε :=
  ⟨Lowers.of_gat h.source, h.allocated, h.region⟩

/-- A flat list is the reassociation of two flat lists. -/
def shape_append : ∀ (A B : List QParamPPMAST),
    Shape (.app (QParamPPMAST.seqAll A) (QParamPPMAST.seqAll B)) (QParamPPMAST.seqAll (A ++ B))
  | [], B => .dropLeft _
  | [a], [] => .dropRight a
  | [a], b :: B => .refl _
  | a :: a' :: A, B => by
      have ih := shape_append (a' :: A) B
      have hne : QParamPPMAST.seqAll (a :: (a' :: A ++ B)) =
          .app a (QParamPPMAST.seqAll (a' :: A ++ B)) := by
        simp [QParamPPMAST.seqAll]
      rw [List.cons_append, hne]
      exact .trans (.assoc _ _ _) (.app (.refl a) ih)

variable {gs : GadgetEnv} {cfg : Placement} {ae : ArrEnv} {dim : Nat} {env : VarEnv}
variable {off D M : Nat}
variable {L : VarEnv → Nat → Circ → BaseCom dim → Prop}

theorem c_eval_useq_fn (A B : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.useq A B) ρ = (c_eval B ∘ c_eval A) ρ := by
  rw [c_eval_useq]; rfl

/-- Sequence: the errors add. -/
theorem GPR.seq [Lowers gs ae dim L] {s0 s1 s2 : ACursor} {a b c : Nat} {x y : Circ} {T1 T2 : List QParamPPMAST}
    {P1 P2 S1 S2 : BaseCom dim} {e1 e2 : ℝ}
    (h1 : GPR cfg s0 s1 ae dim L env off D M a b x T1 P1 S1 e1)
    (h2 : GPR cfg s1 s2 ae dim L env off D M b c y T2 P2 S2 e2) :
    GPR cfg s0 s2 ae dim L env off D M a c (.seq x y) (T1 ++ T2) (Com.useq P1 P2)
      (Com.useq S1 S2) (e1 + e2) :=
  ⟨Lowers.seq h1.source h2.source, QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ h1.allocated h2.allocated,
    (h1.region.seq h2.region).ideal_congr (c_eval_useq_fn S1 S2)⟩

/-- `skip`. -/
theorem GPR.skip [Lowers gs ae dim L] (st : ACursor) (r : Nat) (hD : D ≤ r) (hr : r ≤ M) (hM : M < dim) :
    GPR cfg st st ae dim L env off D M r r .skip [] Com.cskip Com.cskip 0 :=
  ⟨Lowers.of_gat (GAt.skip env off), AllocatedAs.nop cfg st ae dim [], OCapsule.skip r hD hr hM⟩

/-- A source executing to a related channel carries the same packet. -/
theorem GPR.source_congr {s0 s1 : ACursor} {lo hi : Nat} {src src' : Circ}
    {T : List QParamPPMAST} {Cp Cs Cs' : BaseCom dim}
    {ε : ℝ}
    (h : GPR cfg s0 s1 ae dim L env off D M lo hi src T Cp Cs ε)
    (h' : L env off src' Cs') (hr : Related Cs Cs') :
    GPR cfg s0 s1 ae dim L env off D M lo hi src' T Cp Cs' ε :=
  ⟨h', h.allocated, h.region.source_congr hr⟩

/-- `embed`: the scoped ground target keeps the evaluated shift. -/
theorem GPR.embed [Lowers gs ae dim L] {s0 s1 : ACursor} {lo hi : Nat} {o : GExpr} {src : Circ}
    {T : List QParamPPMAST} {Cp Cs : BaseCom dim}
    {ε : ℝ}
    (h : GPR { cfg with dataOff := .add cfg.dataOff (.lit (o.eval env ae)) } s0 s1 ae dim L env
      (off + o.eval env ae) D M lo hi src T Cp Cs ε) :
    GPR cfg s0 s1 ae dim L env off D M lo hi (.embed o src)
      [.embed (.lit (o.eval env ae)) (QParamPPMAST.seqAll T)] Cp Cs ε :=
  ⟨Lowers.embed h.source, by simpa [QParamPPMAST.seqAll] using! h.allocated.embed _,
    h.region⟩

/-- A decided `if`: the ground target is the chosen branch. -/
theorem GPR.ite [Lowers gs ae dim L] {s0 s1 : ACursor} {lo hi : Nat} {p : GPred} {x y : Circ}
    {T : List QParamPPMAST} {Cp Cs : BaseCom dim}
    {ε : ℝ}
    (h : GPR cfg s0 s1 ae dim L env off D M lo hi (if p.eval env ae then x else y) T Cp Cs ε) :
    GPR cfg s0 s1 ae dim L env off D M lo hi (.ite p x y) T Cp Cs ε :=
  ⟨Lowers.ite h.source, h.allocated, h.region⟩

/-- A condition on a retained record, whose wire is the record index itself. -/
theorem allocated_cond {s0 s1 : ACursor} {r : Nat} {b : QParamPPMAST} {C : BaseCom dim}
    (h : AllocatedAs cfg s0 s1 ae dim [] b C) :
    AllocatedAs cfg s0 s1 ae dim [] (.cond ⟨.lit r, .c⟩ b) (Com.meas r C Com.cskip) := by
  obtain ⟨c, actual, halloc, hbc, heq⟩ := h
  refine ⟨Circ.cif (.lit r) c, Com.meas r actual Com.cskip, ?_, ?_, fun ρ ↦ ?_⟩
  · simp [ToCirc.allocCircAt, halloc]
  · simp [Circ.toBaseCom, hbc, nexpr_eval]
  · show c_eval actual _ + _ = c_eval C _ + _
    rw [heq]

/-- **A retained-record branch**: the ground target conditions on the record wire; the region
is the body's, restricted to the branch the record selects. -/
theorem GPR.cond [Lowers gs ae dim L] {s0 s1 : ACursor} {lo hi : Nat} {k : GExpr} {b : Circ} {T : List QParamPPMAST}
    {Cp Cs : BaseCom dim} {ε : ℝ} (hk : k.eval env ae < D)
    (h : GPR cfg s0 s1 ae dim L env off D M lo hi b T Cp Cs ε) :
    GPR cfg s0 s1 ae dim L env off D M lo hi (.cif k b)
      [.cond ⟨.lit (k.eval env ae), .c⟩ (QParamPPMAST.seqAll T)]
      (Com.meas (k.eval env ae) Cp Com.cskip) (Com.meas (k.eval env ae) Cs Com.cskip) ε :=
  ⟨Lowers.cif h.source,
    by simpa [QParamPPMAST.seqAll] using! allocated_cond h.allocated, h.region.cond hk⟩

/-! ## Unrolled loops -/

/-- The target and region columns of a stream of trips, in execution order `ks`. -/
inductive TChain (cfg : Placement) (ae : ArrEnv) (dim D M : Nat)
    (T : Nat → List QParamPPMAST) (P S : Nat → BaseCom dim)
    (ε : Nat → ℝ) :
    ACursor → Nat → ACursor → Nat → List Nat → Prop where
  | nil (s : ACursor) (r : Nat) : TChain cfg ae dim D M T P S ε s r s r []
  | cons {s0 s1 s2 : ACursor} {r0 r1 r2 k : Nat} {ks : List Nat}
      (alloc : AllocatedAs cfg s0 s1 ae dim [] (QParamPPMAST.seqAll (T k)) (P k))
      (region : OCapsule dim D M r0 r1 (P k) (c_eval (S k)) (ε k))
      (tail : TChain cfg ae dim D M T P S ε s1 r1 s2 r2 ks) :
      TChain cfg ae dim D M T P S ε s0 r0 s2 r2 (k :: ks)

theorem TChain.fold {T : Nat → List QParamPPMAST}
    {P S : Nat → BaseCom dim} {ε : Nat → ℝ}
    {s1 s2 : ACursor} {r1 r2 : Nat} {ks : List Nat}
    (h : TChain cfg ae dim D M T P S ε s1 r1 s2 r2 ks) :
    ∀ {s0 : ACursor} {r0 : Nat} {A : List QParamPPMAST} {Cp Cs : BaseCom dim}
      {e0 : ℝ},
      AllocatedAs cfg s0 s1 ae dim [] (QParamPPMAST.seqAll A) Cp →
      OCapsule dim D M r0 r1 Cp (c_eval Cs) e0 →
      AllocatedAs cfg s0 s2 ae dim [] (QParamPPMAST.seqAll (A ++ ks.flatMap T))
          (ks.foldl (fun C k ↦ Com.useq C (P k)) Cp) ∧
        OCapsule dim D M r0 r2 (ks.foldl (fun C k ↦ Com.useq C (P k)) Cp)
          (c_eval (ks.foldl (fun C k ↦ Com.useq C (S k)) Cs))
          (e0 + (ks.map ε).sum) := by
  induction h with
  | nil s r => intro _ _ A _ _ _ ha hc; simpa using! And.intro ha hc
  | @cons s0' s1' s2' r0' r1' r2' k ks alloc region tail ih =>
      intro s0 r0 A Cp Cs e0 ha hc
      have := ih (QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ ha alloc)
        ((hc.seq region).ideal_congr (c_eval_useq_fn Cs (S k)))
      simpa [List.flatMap_cons, List.append_assoc, add_assoc] using! this

theorem rel_foldl_foldr (S : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (A : BaseCom dim),
      Related (ks.foldl (fun C k ↦ Com.useq C (S k)) A)
        (Com.useq A (ks.foldr (fun k acc ↦ Com.useq (S k) acc) Com.cskip))
  | [], A => rel_symm (rel_skipR A)
  | k :: ks, A => by
      simp only [List.foldl_cons, List.foldr_cons]
      exact rel_trans (rel_foldl_foldr S ks _) (rel_assoc A (S k) _)

variable {v : String} {body : Circ} {s0 s1 : ACursor} {r0 r1 : Nat}
variable {T : Nat → List QParamPPMAST} {P S : Nat → BaseCom dim}
variable {ε : Nat → ℝ}

/-- **An ascending loop, unrolled**: the trips' ground targets in order, each trip's source at
its own binder value, regions chained; the loop's error is the sum of its trips'. -/
theorem GPR.forRange [Lowers gs ae dim L] {lo hi : GExpr} (hD : D ≤ r0) (hr : r0 ≤ M) (hM : M < dim)
    (chain : TChain cfg ae dim D M T P S ε s0 r0 s1 r1
      (List.range (hi.eval env ae - lo.eval env ae)))
    (trips : ∀ k < hi.eval env ae - lo.eval env ae,
      L ((v, lo.eval env ae + k) :: env) off body (S k)) :
    GPR cfg s0 s1 ae dim L env off D M r0 r1 (.forRange v lo hi body)
      ((List.range (hi.eval env ae - lo.eval env ae)).flatMap T)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldl (fun C k ↦ Com.useq C (P k)) Com.cskip)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldl (fun C k ↦ Com.useq C (S k)) Com.cskip)
      (((List.range (hi.eval env ae - lo.eval env ae)).map ε).sum) := by
  obtain ⟨ha, hc⟩ := chain.fold (A := []) (AllocatedAs.nop cfg s0 ae dim [])
    (OCapsule.skip r0 hD hr hM)
  exact ⟨Lowers.forRange S trips, by simpa using! ha, by simpa using! hc⟩

/-- A head-first loop: the same trips, the source's right-nested sequence. -/
theorem GPR.forRangeH [Lowers gs ae dim L] {lo hi : GExpr} (hD : D ≤ r0) (hr : r0 ≤ M) (hM : M < dim)
    (chain : TChain cfg ae dim D M T P S ε s0 r0 s1 r1
      (List.range (hi.eval env ae - lo.eval env ae)))
    (trips : ∀ k < hi.eval env ae - lo.eval env ae,
      L ((v, lo.eval env ae + k) :: env) off body (S k)) :
    GPR cfg s0 s1 ae dim L env off D M r0 r1 (.forRangeH v lo hi body)
      ((List.range (hi.eval env ae - lo.eval env ae)).flatMap T)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldl (fun C k ↦ Com.useq C (P k)) Com.cskip)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldr (fun k acc ↦ Com.useq (S k) acc)
        Com.cskip)
      (((List.range (hi.eval env ae - lo.eval env ae)).map ε).sum) := by
  obtain ⟨ha, hc⟩ := chain.fold (A := []) (AllocatedAs.nop cfg s0 ae dim [])
    (OCapsule.skip r0 hD hr hM)
  have hc' : OCapsule dim D M r0 r1
      ((List.range (hi.eval env ae - lo.eval env ae)).foldl (fun C k ↦ Com.useq C (P k)) Com.cskip)
      (c_eval ((List.range (hi.eval env ae - lo.eval env ae)).foldl
        (fun C k ↦ Com.useq C (S k)) Com.cskip))
      (((List.range (hi.eval env ae - lo.eval env ae)).map ε).sum) := by simpa using! hc
  exact ⟨Lowers.forRangeH S trips, by simpa using! ha,
    hc'.source_congr (rel_trans (rel_foldl_foldr S _ _) (rel_skipL _))⟩

/-- A descending loop: trips in decreasing binder order. -/
theorem GPR.forRangeDown [Lowers gs ae dim L] {hi : GExpr} (hD : D ≤ r0) (hr : r0 ≤ M) (hM : M < dim)
    (chain : TChain cfg ae dim D M T P S ε s0 r0 s1 r1
      (List.range (hi.eval env ae)).reverse)
    (trips : ∀ k < hi.eval env ae, L ((v, k) :: env) off body (S k)) :
    GPR cfg s0 s1 ae dim L env off D M r0 r1 (.forRangeDown v hi body)
      ((List.range (hi.eval env ae)).reverse.flatMap T)
      ((List.range (hi.eval env ae)).reverse.foldl (fun C k ↦ Com.useq C (P k)) Com.cskip)
      ((List.range (hi.eval env ae)).reverse.foldl (fun C k ↦ Com.useq C (S k)) Com.cskip)
      (((List.range (hi.eval env ae)).reverse.map ε).sum) := by
  obtain ⟨ha, hc⟩ := chain.fold (A := []) (AllocatedAs.nop cfg s0 ae dim [])
    (OCapsule.skip r0 hD hr hM)
  exact ⟨Lowers.forRangeDown S trips, by simpa using! ha, by simpa using! hc⟩

end FormalRV.Descent.Passes
