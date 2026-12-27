import FormalRV.Descent.Passes.Ground.GroundSound
import FormalRV.Descent.Passes.Printed

/-!
# The printer at a parameter point

A `.qppm` artifact is the printed compilation: every index through the verified normaliser, a
source measurement spelled as a single-`Z` Pauli measurement, one flat `App` chain.  At a
parameter point the normaliser is invisible (`inst_canon`), the measurement spelling acts
instruction by instruction (`inst_measNorm`), and the flattening is invisible (`inst_normApp`).
Gadget libraries are printed body by body, and each lemma carries the library along.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm normApp leavesOf railNorm)

local notation "canon" => GExpr.canonOrSelf

/-- A library, every body rewritten. -/
def mapBodies (h : QParamPPMAST → QParamPPMAST) (genv : PPMGadgetEnv) : PPMGadgetEnv :=
  genv.map fun g ↦ { g with body := h g.body }

theorem find_mapBodies (h : QParamPPMAST → QParamPPMAST) (genv : PPMGadgetEnv) (name : String) :
    (mapBodies h genv).find? (fun g ↦ g.name == name) =
      (genv.find? (fun g ↦ g.name == name)).map fun g ↦ { g with body := h g.body } := by
  simp only [mapBodies, List.find?_map]
  rfl

theorem instOver_map (ks : List Nat) (g : Nat → Option (List QParamPPMAST))
    (m : QParamPPMAST → QParamPPMAST) :
    instOver ks (fun k ↦ (g k).map (·.map m)) = (instOver ks g).map (·.map m) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [instOver, Option.bind_eq_bind, ih]
    cases g k <;> cases instOver ks g <;> simp

theorem instOver_congr_eq (ks : List Nat) (g g' : Nat → Option (List QParamPPMAST))
    (h : ∀ k, g k = g' k) : instOver ks g = instOver ks g' := by
  have : g = g' := funext h
  rw [this]

/-! ## The index normaliser -/

theorem inst_canon (genv : PPMGadgetEnv) (ae : ArrEnv) :
    ∀ (f : Nat) (env : VarEnv) (p : QParamPPMAST),
      inst (mapBodies (QParamPPMAST.mapExprs canon) genv) ae f env (p.mapExprs canon) =
        inst genv ae f env p := by
  intro f
  induction f with
  | zero => intro env p; rfl
  | succ f ih =>
    intro env p
    cases p with
    | nop => rfl
    | meas q c => simp [inst, QParamPPMAST.mapExprs, litE_canon]
    | measP P d =>
        simp [inst, QParamPPMAST.mapExprs, List.map_map, Function.comp_def, litF_canon ae,
          litC_canon ae]
    | frameP P =>
        simp [inst, QParamPPMAST.mapExprs, List.map_map, Function.comp_def, litF_canon ae]
    | prepMagic sp a => simp [inst, QParamPPMAST.mapExprs, litE_canon]
    | prepAutoCcz a => simp [inst, QParamPPMAST.mapExprs, litE_canon]
    | app a b => simp [inst, QParamPPMAST.mapExprs, ih]
    | cond c b => simp [inst, QParamPPMAST.mapExprs, ih, litC_canon ae]
    | condNot c b => simp [inst, QParamPPMAST.mapExprs, ih, litC_canon ae]
    | embed o b => simp [inst, QParamPPMAST.mapExprs, ih, litE_canon]
    | ite c a b => simp [inst, QParamPPMAST.mapExprs, ih, gpred_canon_eval ae]
    | forRange v lo hi b =>
        simp [inst, QParamPPMAST.mapExprs, ih, GExpr.canonOrSelf_eval]
    | forRangeH v lo hi b =>
        simp [inst, QParamPPMAST.mapExprs, ih, GExpr.canonOrSelf_eval]
    | forRangeDown v hi b =>
        simp [inst, QParamPPMAST.mapExprs, ih, GExpr.canonOrSelf_eval]
    | call name args place =>
        simp only [inst, QParamPPMAST.mapExprs, find_mapBodies, Option.bind_eq_bind]
        cases genv.find? (fun g ↦ g.name == name) with
        | none => rfl
        | some g =>
          simp only [Option.map_some, Option.bind_some, List.length_map,
            groundPlace_canon ae, List.map_map, Function.comp_def, GExpr.canonOrSelf_eval, ih]
    | gate g => rfl
    | rot r => rfl
    | frameC r => rfl
    | ppmRot _ _ _ _ _ _ _ _ =>
        simp [inst, QParamPPMAST.mapExprs, List.map_map, Function.comp_def, litF_canon ae,
          litE_canon]
    | parityC v n s q d =>
        simp [inst, QParamPPMAST.mapExprs, CSite.mapExprs, paritySel, GExpr.canonOrSelf_eval,
          gpred_canon_eval ae, litC, litE_canon]

/-! ## The measurement spelling -/

theorem measNorm_embed (o b : _) : measNorm (.embed o b) = .embed o (measNorm b) := rfl
theorem measNorm_cond (c b : _) : measNorm (.cond c b) = .cond c (measNorm b) := rfl
theorem measNorm_condNot (c b : _) : measNorm (.condNot c b) = .condNot c (measNorm b) := rfl

theorem inst_measNorm (genv : PPMGadgetEnv) (ae : ArrEnv) :
    ∀ (f : Nat) (env : VarEnv) (p : QParamPPMAST),
      inst (mapBodies measNorm genv) ae f env (measNorm p) =
        (inst genv ae f env p).map (·.map measNorm) := by
  intro f
  induction f with
  | zero => intro env p; rfl
  | succ f ih =>
    intro env p
    cases p with
    | nop => rfl
    | meas q c => rfl
    | measP P d => rfl
    | frameP P => rfl
    | prepMagic sp a => rfl
    | parityC v n s q d => rfl
    | prepAutoCcz a => rfl
    | app a b =>
        show inst _ ae (f + 1) env (.app (measNorm a) (measNorm b)) = _
        simp only [inst, Option.bind_eq_bind, ih]
        cases inst genv ae f env a <;> cases inst genv ae f env b <;> simp
    | cond c b =>
        show inst _ ae (f + 1) env (.cond c (measNorm b)) = _
        simp only [inst, Option.bind_eq_bind, ih]
        cases inst genv ae f env b <;> simp [measNorm_cond, measNorm_seqAll]
    | condNot c b =>
        show inst _ ae (f + 1) env (.condNot c (measNorm b)) = _
        simp only [inst, Option.bind_eq_bind, ih]
        cases inst genv ae f env b <;> simp [measNorm_condNot, measNorm_seqAll]
    | embed o b =>
        show inst _ ae (f + 1) env (.embed o (measNorm b)) = _
        simp only [inst, Option.bind_eq_bind, ih]
        cases inst genv ae f env b <;> simp [measNorm_embed, measNorm_seqAll]
    | ite c a b =>
        show inst _ ae (f + 1) env (.ite c (measNorm a) (measNorm b)) = _
        simp only [inst]
        split <;> exact ih env _
    | forRange v lo hi b =>
        show inst _ ae (f + 1) env (.forRange v lo hi (measNorm b)) = _
        simp only [inst, ih, instOver_map]
    | forRangeH v lo hi b =>
        show inst _ ae (f + 1) env (.forRangeH v lo hi (measNorm b)) = _
        simp only [inst, ih, instOver_map]
    | forRangeDown v hi b =>
        show inst _ ae (f + 1) env (.forRangeDown v hi (measNorm b)) = _
        simp only [inst, ih, instOver_map]
    | call name args place =>
        show inst _ ae (f + 1) env (.call name args place) = _
        simp only [inst, find_mapBodies, Option.bind_eq_bind]
        cases genv.find? (fun g ↦ g.name == name) with
        | none => rfl
        | some g =>
          simp only [Option.map_some, Option.bind_some]
          split
          · rfl
          · cases groundPlace env ae place with
            | none => rfl
            | some s =>
              simp only [Option.bind_some, ih]
              cases inst genv ae f (g.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env)
                  g.body with
              | none => rfl
              | some x =>
                cases s <;> simp [measNorm_embed, measNorm_seqAll]
    | gate g => rfl
    | rot r => rfl
    | frameC r => rfl
    | ppmRot _ _ _ _ _ _ _ _ => rfl

/-! ## The flattening -/

theorem instOver_inv : ∀ (ks : List Nat) (g : Nat → Option (List QParamPPMAST))
    (G : List QParamPPMAST), instOver ks g = some G →
      ∃ L : Nat → List QParamPPMAST, (∀ k ∈ ks, g k = some (L k)) ∧ G = ks.flatMap L
  | [], _, G, h => ⟨fun _ ↦ [], by simp, by simpa [instOver] using! h.symm⟩
  | k :: ks, g, G, h => by
      simp only [instOver, Option.bind_eq_bind] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at h
      obtain ⟨L, hL, rfl⟩ := instOver_inv ks g y hy
      classical
      refine ⟨fun j ↦ if j = k then x else L j, fun j hj ↦ ?_, ?_⟩
      · by_cases hjk : j = k
        · subst hjk; simp [hx]
        · simp only [hjk, ite_false]
          exact hL j (by simpa [hjk] using! hj)
      · rw [← h]
        simp only [List.flatMap_cons]
        congr 1
        refine List.flatMap_congr (fun j hj ↦ ?_)
        by_cases hjk : j = k
        · subst hjk
          have := (hL j hj).symm.trans hx
          simp only [ite_true]
          exact Option.some.inj this
        · simp [hjk]

theorem Inst.call {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {name : String}
    {args : List GExpr} {place : MapExpr} {g : PPMGadget} {s : Option GExpr}
    {X : List QParamPPMAST}
    (hg : genv.find? (fun g ↦ g.name == name) = some g) (har : g.params.length = args.length)
    (hp : groundPlace env ae place = some s)
    (hx : Inst genv ae (g.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) g.body X) :
    Inst genv ae env (.call name args place)
      (match s with
       | none => X
       | some o => [.embed o (QParamPPMAST.seqAll X)]) := by
  obtain ⟨f, hf⟩ := hx
  refine ⟨f + 1, ?_⟩
  simp only [inst, Option.bind_eq_bind, hg, Option.bind_some, har, bne_self_eq_false,
    Bool.false_eq_true, ite_false, hp, hf]
  cases s <;> rfl

theorem normApp_seqAll_one (p : QParamPPMAST) (h : leavesOf p = [p]) : normApp p = p := by
  simp [normApp, h, QParamPPMAST.seqAll]

/-- **The flattening is invisible at a parameter point.** -/
theorem inst_normApp (genv : PPMGadgetEnv) (ae : ArrEnv) :
    ∀ (f : Nat) (env : VarEnv) (p : QParamPPMAST) (G : List QParamPPMAST),
      inst genv ae f env p = some G →
      Inst (mapBodies normApp genv) ae env (normApp p) G := by
  intro f
  induction f with
  | zero => intro env p G h; simp [inst] at h
  | succ f ih =>
    intro env p G h
    cases p with
    | nop =>
        simp only [inst, Option.some.injEq] at h
        subst h
        exact ⟨1, rfl⟩
    | meas q c =>
        simp only [inst, Option.some.injEq] at h
        subst h
        exact ⟨1, rfl⟩
    | measP P d =>
        simp only [inst, Option.some.injEq] at h
        subst h
        exact ⟨1, rfl⟩
    | frameP P =>
        simp only [inst, Option.some.injEq] at h
        subst h
        exact ⟨1, rfl⟩
    | prepMagic sp a =>
        simp only [inst, Option.some.injEq] at h
        subst h
        exact ⟨1, rfl⟩
    | prepAutoCcz a =>
        simp only [inst, Option.some.injEq] at h
        subst h
        exact ⟨1, rfl⟩
    | parityC v n s q d =>
        simp only [inst, Option.some.injEq] at h
        subst h
        exact ⟨1, rfl⟩
    | app a b =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨A, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨B, hb, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        exact Inst.seqAll_append (ih env a A ha) (ih env b B hb)
    | cond c b =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨B, hb, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        exact (ih env b B hb).cond
    | condNot c b =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨B, hb, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        exact (ih env b B hb).condNot
    | embed o b =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨B, hb, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        exact (ih env b B hb).embed
    | ite c a b =>
        simp only [inst] at h
        show Inst _ ae env (.ite c (normApp a) (normApp b)) G
        refine Inst.ite ?_
        split at h
        · rw [ite_eq_left (by assumption)]; exact ih env a G h
        · rw [ite_eq_right (by assumption)]; exact ih env b G h
    | forRange v lo hi b =>
        simp only [inst] at h
        obtain ⟨L, hL, rfl⟩ := instOver_inv _ _ G h
        show Inst _ ae env (.forRange v lo hi (normApp b)) _
        exact Inst.forRange (fun k hk ↦ ih _ b (L k) (hL k (List.mem_range.mpr hk)))
    | forRangeH v lo hi b =>
        simp only [inst] at h
        obtain ⟨L, hL, rfl⟩ := instOver_inv _ _ G h
        show Inst _ ae env (.forRangeH v lo hi (normApp b)) _
        exact Inst.forRangeH (fun k hk ↦ ih _ b (L k) (hL k (List.mem_range.mpr hk)))
    | forRangeDown v hi b =>
        simp only [inst] at h
        obtain ⟨L, hL, rfl⟩ := instOver_inv _ _ G h
        show Inst _ ae env (.forRangeDown v hi (normApp b)) _
        exact Inst.forRangeDown (fun k hk ↦ ih _ b (L k) (hL k (by simpa using! hk)))
    | call name args place =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · simp at h
        · rename_i har
          obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨X, hX, h⟩ := Option.bind_eq_some_iff.mp h
          have hx := ih _ g.body X hX
          have hg' : (mapBodies normApp genv).find? (fun g ↦ g.name == name) =
              some { g with body := normApp g.body } := by
            rw [find_mapBodies, hg]; rfl
          have := Inst.call (s := s) hg' (by simpa using! har) hs hx
          show Inst _ ae env (.call name args place) G
          cases s <;>
            (simp only [Option.pure_def, Option.some.injEq] at h; subst h; simpa using! this)
    | gate g => simp [inst] at h
    | rot r => simp [inst] at h
    | frameC r => simp [inst] at h
    | ppmRot _ _ _ _ _ _ _ _ =>
        simp only [inst, Option.some.injEq] at h
        subst h
        exact ⟨1, rfl⟩

/-- The library a printed artifact carries: each compiled body printed. -/
def printedLib (genv : PPMGadgetEnv) : PPMGadgetEnv := mapBodies printed genv

/-- **A printed body at a parameter point** is the compiled body's instantiation, with the
printer's measurement spelling. -/
theorem inst_printed (genv : PPMGadgetEnv) (ae : ArrEnv) (env : VarEnv) (p : QParamPPMAST)
    (G : List QParamPPMAST) (h : Inst genv ae env p G) :
    Inst (printedLib genv) ae env (printed p) (G.map measNorm) := by
  obtain ⟨f, hf⟩ := h
  have h1 : inst (mapBodies (QParamPPMAST.mapExprs canon) genv) ae f env (p.mapExprs canon) =
      some G := by rw [inst_canon]; exact hf
  have h2 := inst_measNorm (mapBodies (QParamPPMAST.mapExprs canon) genv) ae f env
    (p.mapExprs canon)
  rw [h1] at h2
  have h3 := inst_normApp _ ae f env _ _ h2
  have hlib : mapBodies normApp (mapBodies measNorm (mapBodies (QParamPPMAST.mapExprs canon) genv)) =
      printedLib genv := by
    simp [printedLib, mapBodies, List.map_map, Function.comp_def, printed, railNorm]
  rw [hlib] at h3
  simpa [printed, railNorm] using! h3

end FormalRV.Descent.Passes
