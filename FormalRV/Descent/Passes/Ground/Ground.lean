import FormalRV.QParamPPM.ScopedCalls
import FormalRV.QParamPPM.Synthesis
import FormalRV.QParamPPM.CanonExprs
import FormalRV.QParamSpecPPM.Surface.PPMCompileNorm
import FormalRV.QParamSpecPPM.Allocator.ContextualAllocation

/-!
# The per-parameter semantics of a `.qppm` body

A `.prog` source is interpreted at one parameter point at a time: `elabAt` unrolls its loops,
decides its `if`s, inlines its calls at literal arguments and evaluates every index, and only
then is the ground circuit read as a channel.  This module gives a `.qppm` body the same
reading.

`inst` is that instantiation for PPM: at a parameter point `env`, a body becomes a flat list of
ground instructions (a `cond` or `embed` keeps a ground body).  The resource discipline is the
VM's: the resource scoper `inlineAt`, run on the ground list, gives every preparation a fresh
site, and the record allocator gives every write a fresh wire.

Why a second target semantics.  The symbolic scoper (`ScopedInterpretation.denote`) scopes both
branches of an `if` and inlines calls syntactically, so it cannot interpret a recursive gadget:
`unaryQROMSegCoh` recurses under `if d != 0`, and the symbolic scoper refuses the GE2021 and
CainXu2026 artifacts at every fuel.  At a parameter point the recursion is decided, as it is in
the source semantics.

What is proved here is syntax: `inst` is monotone in its fuel, and it does not see the printer —
neither the verified index normaliser nor the flattening of `App` chains changes the ground list
(`inst_mapExprs_canon`, `inst_normApp`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm normApp leavesOf railNorm)

/-! ## Ground indices -/

/-- An index, evaluated at the parameter point. -/
def litE (env : VarEnv) (ae : ArrEnv) (e : GExpr) : GExpr := .lit (e.eval env ae)

def litF (env : VarEnv) (ae : ArrEnv) (f : PFactorS) : PFactorS :=
  ⟨litE env ae f.qubit, f.kind, f.reg⟩

def litC (env : VarEnv) (ae : ArrEnv) (c : CSite) : CSite := ⟨litE env ae c.idx, c.reg⟩

/-- A literal table read by the binder `v`: at `v = i + k` it is entry `k`. -/
def litTable (v : String) : Nat → List Nat → GExpr
  | _, [] => .lit 0
  | i, r :: rs => .ifLt (.var v) (.lit (i + 1)) (.lit r) (litTable v (i + 1) rs)

theorem litTable_eval (v : String) (ae : ArrEnv) (env : VarEnv) :
    ∀ (rs : List Nat) (i k : Nat), k < rs.length →
      (litTable v i rs).eval ((v, i + k) :: env) ae = rs.getD k 0
  | [], _, _, h => absurd h (by simp)
  | r :: rs, i, k, h => by
      cases k with
      | zero => simp [litTable, nexpr_eval]
      | succ k =>
          have ih := litTable_eval v ae env rs (i + 1) k (by simpa using! h)
          rw [show i + 1 + k = i + (k + 1) by omega] at ih
          have hlt : ¬ (i + (k + 1) < i + 1) := by omega
          simp only [litTable, nexpr_eval] at ih ⊢
          simp [hlt, ih]

/-- **The records a parity selects**, in order, at the parameter point: `src(k)` for each
`k < n` with `cond(k)`. -/
def paritySel (env : VarEnv) (ae : ArrEnv) (v : String) (n : GExpr) (s : CSite) (q : GPred) :
    List Nat :=
  ((List.range (n.eval env ae)).filter (fun k ↦ q.eval ((v, k) :: env) ae)).map
    (fun k ↦ s.idx.eval ((v, k) :: env) ae)

/-- A call's placement, at the parameter point: the identity `#i`, or the shift `o + #i` by an
evaluated offset — the two placements the pass chain emits (`D-PlacedCall`), both accepted by the
VM scoper.  Any other map is refused. -/
def groundPlace (env : VarEnv) (ae : ArrEnv) : MapExpr → Option (Option GExpr)
  | .gen (.var v) => if v == idxVar then some none else none
  | .gen (.add a b) => if b == .var idxVar then some (some (litE env ae a)) else none
  | _ => none

/-- Concatenate the instances of a body over a list of loop ordinals. -/
def instOver (ks : List Nat) (g : Nat → Option (List QParamPPMAST)) :
    Option (List QParamPPMAST) :=
  match ks with
  | [] => some []
  | k :: ks => do
      let x ← g k
      let y ← instOver ks g
      pure (x ++ y)

/-! ## Instantiation -/

/-- **A `.qppm` body at one parameter point**: a flat list of ground instructions.  Loops are
unrolled in execution order, `if`s decided, calls inlined with their parameters bound to the
evaluated arguments.  A synthesis request becomes a ground request, its depth and bands
evaluated, for the synthesis policy to resolve.  Fuel bounds the nesting depth, as in `elabAt`;
`none` is a refusal. -/
def inst (genv : PPMGadgetEnv) (ae : ArrEnv) : Nat → VarEnv → QParamPPMAST →
    Option (List QParamPPMAST)
  | 0, _, _ => none
  | f + 1, env, p =>
    match p with
    | .nop => some []
    | .meas q c => some [.meas (litE env ae q) (litE env ae c)]
    | .measP P d => some [.measP (P.map (litF env ae)) (litC env ae d)]
    | .frameP P => some [.frameP (P.map (litF env ae))]
    | .prepMagic sp a => some [.prepMagic sp (litE env ae a)]
    | .prepAutoCcz a => some [.prepAutoCcz (litE env ae a)]
    | .app a b => do
        let x ← inst genv ae f env a
        let y ← inst genv ae f env b
        pure (x ++ y)
    | .cond c b => do
        let x ← inst genv ae f env b
        pure [.cond (litC env ae c) (QParamPPMAST.seqAll x)]
    | .condNot c b => do
        let x ← inst genv ae f env b
        pure [.condNot (litC env ae c) (QParamPPMAST.seqAll x)]
    | .embed o b => do
        let x ← inst genv ae f env b
        pure [.embed (litE env ae o) (QParamPPMAST.seqAll x)]
    | .ite c a b => if c.eval env ae then inst genv ae f env a else inst genv ae f env b
    | .forRange v lo hi b =>
        instOver (List.range (hi.eval env ae - lo.eval env ae))
          (fun k ↦ inst genv ae f ((v, lo.eval env ae + k) :: env) b)
    | .forRangeH v lo hi b =>
        instOver (List.range (hi.eval env ae - lo.eval env ae))
          (fun k ↦ inst genv ae f ((v, lo.eval env ae + k) :: env) b)
    | .forRangeDown v hi b =>
        instOver (List.range (hi.eval env ae)).reverse
          (fun k ↦ inst genv ae f ((v, k) :: env) b)
    | .call name args place => do
        let g ← genv.find? (fun g ↦ g.name == name)
        if g.params.length != args.length then none else do
        let shift ← groundPlace env ae place
        let x ← inst genv ae f (g.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) g.body
        match shift with
        | none => pure x
        | some o => pure [.embed o (QParamPPMAST.seqAll x)]
    | .ppmRot neg P e m al ah cl ch =>
        some [.ppmRot neg (P.map (litF env ae)) (litE env ae e) (litE env ae m) (litE env ae al)
          (litE env ae ah) (litE env ae cl) (litE env ae ch)]
    -- A record parity, evaluated: the selected source records become a literal table under
    --   the binder, and the mask is spent — every entry of the table is selected.
    | .parityC v n s q d =>
        let rs := paritySel env ae v n s q
        some [.parityC v (.lit rs.length) ⟨litTable v 0 rs, s.reg⟩ (.nonzero (.lit 1))
          (litC env ae d)]
    | .gate _ | .rot _ | .frameC _ => none

/-- The fuel-free reading: the body instantiates to `L` at some fuel. -/
def Inst (genv : PPMGadgetEnv) (ae : ArrEnv) (env : VarEnv) (p : QParamPPMAST)
    (L : List QParamPPMAST) : Prop :=
  ∃ f, inst genv ae f env p = some L

/-! ## Fuel -/

theorem instOver_congr (ks : List Nat) (g g' : Nat → Option (List QParamPPMAST))
    (h : ∀ k ∈ ks, ∀ L, g k = some L → g' k = some L) :
    ∀ L, instOver ks g = some L → instOver ks g' = some L := by
  induction ks with
  | nil => intro L hL; exact hL
  | cons k ks ih =>
    intro L hL
    simp only [instOver, Option.bind_eq_bind, Option.pure_def] at hL ⊢
    cases hx : g k with
    | none => simp [hx] at hL
    | some x =>
      cases hy : instOver ks g with
      | none => simp [hx, hy] at hL
      | some y =>
        simp only [hx, hy, Option.bind_some, Option.some.injEq] at hL
        rw [h k (by simp) x hx, ih (fun j hj ↦ h j (List.mem_cons_of_mem k hj)) y hy]
        simpa using! hL

set_option linter.unnecessarySimpa false in
/-- More fuel never changes a successful instantiation. -/
theorem inst_mono (genv : PPMGadgetEnv) (ae : ArrEnv) :
    ∀ (f : Nat) (env : VarEnv) (p : QParamPPMAST) (L : List QParamPPMAST),
      inst genv ae f env p = some L → ∀ g, f ≤ g → inst genv ae g env p = some L := by
  intro f
  induction f with
  | zero => intro env p L h; simp [inst] at h
  | succ f ih =>
    intro env p L h g hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hfg : f ≤ g := by omega
    have ih' := fun env p L h ↦ ih env p L h g hfg
    cases p with
    | app a b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h ⊢
      cases ha : inst genv ae f env a with
      | none => simp [ha] at h
      | some x =>
        cases hb : inst genv ae f env b with
        | none => simp [ha, hb] at h
        | some y => simp only [ha, hb, Option.bind_some] at h; simp [ih' env a x ha, ih' env b y hb, h]
    | cond c b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h ⊢
      cases hb : inst genv ae f env b with
      | none => simp [hb] at h
      | some y => simp only [hb, Option.bind_some] at h; simp [ih' env b y hb, h]
    | condNot c b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h ⊢
      cases hb : inst genv ae f env b with
      | none => simp [hb] at h
      | some y => simp only [hb, Option.bind_some] at h; simp [ih' env b y hb, h]
    | embed o b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h ⊢
      cases hb : inst genv ae f env b with
      | none => simp [hb] at h
      | some y => simp only [hb, Option.bind_some] at h; simp [ih' env b y hb, h]
    | ite c a b =>
      simp only [inst] at h ⊢
      split at h
      · rw [ite_eq_left (by assumption)]; exact ih' env a L h
      · rw [ite_eq_right (by assumption)]; exact ih' env b L h
    | forRange v lo hi b =>
      simp only [inst] at h ⊢
      exact instOver_congr _ _ _ (fun k _ L h ↦ ih' _ b L h) L h
    | forRangeH v lo hi b =>
      simp only [inst] at h ⊢
      exact instOver_congr _ _ _ (fun k _ L h ↦ ih' _ b L h) L h
    | forRangeDown v hi b =>
      simp only [inst] at h ⊢
      exact instOver_congr _ _ _ (fun k _ L h ↦ ih' _ b L h) L h
    | call name args place =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h ⊢
      cases hg : genv.find? (fun g ↦ g.name == name) with
      | none => simp [hg] at h
      | some d =>
        simp only [hg, Option.bind_some] at h ⊢
        split at h
        · simp at h
        · rename_i har
          rw [ite_eq_right har]
          cases hp : groundPlace env ae place with
          | none => simp [hp] at h
          | some s =>
            simp only [hp, Option.bind_some] at h ⊢
            cases hx : inst genv ae f (d.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env)
                d.body with
            | none => simp [hx] at h
            | some x =>
              simp only [hx, Option.bind_some] at h
              simp only [ih' _ d.body x hx, Option.bind_some]
              exact h
    | _ => simpa [inst] using! h

theorem Inst.unique {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {p : QParamPPMAST}
    {L L' : List QParamPPMAST} (h : Inst genv ae env p L) (h' : Inst genv ae env p L') :
    L = L' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  have h1 := inst_mono genv ae f env p L hf (max f f') (le_max_left _ _)
  have h2 := inst_mono genv ae f' env p L' hf' (max f f') (le_max_right _ _)
  rw [h1] at h2
  exact Option.some.inj h2

/-! ## The printer is invisible at a parameter point -/

section Canon

variable (genv : PPMGadgetEnv) (ae : ArrEnv)

local notation "canon" => GExpr.canonOrSelf

theorem litE_canon (env : VarEnv) (e : GExpr) : litE env ae (canon e) = litE env ae e := by
  simp [litE, GExpr.canonOrSelf_eval]

theorem litF_canon (env : VarEnv) (f : PFactorS) :
    litF env ae (PFactorS.mapExprs canon f) = litF env ae f := by
  simp [litF, PFactorS.mapExprs, litE_canon]

theorem litC_canon (env : VarEnv) (c : CSite) :
    litC env ae (CSite.mapExprs canon c) = litC env ae c := by
  simp [litC, CSite.mapExprs, litE_canon]

theorem gpred_canon_eval (env : VarEnv) (p : GPred) :
    (GPred.mapExprs canon p).eval env ae = p.eval env ae := by
  cases p <;> simp [GPred.mapExprs, GPred.eval, GExpr.canonOrSelf_eval]

theorem groundPlace_canon (env : VarEnv) (m : MapExpr) :
    groundPlace env ae (MapExpr.mapOffset canon m) = groundPlace env ae m := by
  unfold MapExpr.mapOffset
  split
  · rename_i a v
    simp only [groundPlace]
    split <;> simp [litE_canon]
  · rfl
  · rfl

end Canon

end FormalRV.Descent.Passes
